import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance concatenating_numbers_dp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def compare_concatenated_order_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_length" ) )) # Int |-> ((Znth right lens (0 : Int))))
  ** ((( &( "left_length" ) )) # Int |-> ((Znth left lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (((Znth left lens (0 : Int)) + (Znth right lens (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_length" ) )) # Int |-> ((Znth right lens (0 : Int))))
  ** ((( &( "left_length" ) )) # Int |-> ((Znth left lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (((Znth left lens (0 : Int)) + (Znth right lens (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ”
)

noncomputable def compare_concatenated_order_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_length" ) )) # Int |-> ((Znth right lens (0 : Int))))
  ** ((( &( "left_length" ) )) # Int |-> ((Znth left lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (((Znth left lens (0 : Int)) + (Znth right lens (0 : Int))) <= INT_MAX) ”

noncomputable def compare_concatenated_order_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_length" ) )) # Int |-> ((Znth right lens (0 : Int))))
  ** ((( &( "left_length" ) )) # Int |-> ((Znth left lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ ((INT_MIN) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ”

noncomputable def compare_concatenated_order_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((( &( "position" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |-> (((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))))
  ** (intArray.full lengths count lens)
  ** ((( &( "right_length" ) )) # Int |-> ((Znth right lens (0 : Int))))
  ** ((( &( "left_length" ) )) # Int |-> ((Znth left lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def compare_concatenated_order_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (((left * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * number_width) + position)) ”

noncomputable def compare_concatenated_order_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((left * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * number_width)) ”

noncomputable def compare_concatenated_order_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((((right * number_width) + position) - left_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((right * number_width) + position) - left_length)) ”

noncomputable def compare_concatenated_order_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (((right * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right * number_width) + position)) ”

noncomputable def compare_concatenated_order_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((right * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right * number_width)) ”

noncomputable def compare_concatenated_order_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ (((right * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right * number_width) + position)) ”

noncomputable def compare_concatenated_order_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ ((right * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right * number_width)) ”

noncomputable def compare_concatenated_order_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ ((((left * number_width) + position) - right_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((left * number_width) + position) - right_length)) ”

noncomputable def compare_concatenated_order_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ (((left * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * number_width) + position)) ”

noncomputable def compare_concatenated_order_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ ((left * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * number_width)) ”

noncomputable def compare_concatenated_order_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** ((( &( "right_then_left" ) )) # Int |-> (right_then_left))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def compare_concatenated_order_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** ((( &( "right_then_left" ) )) # Int |-> (right_then_left))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def compare_concatenated_order_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** ((( &( "right_then_left" ) )) # Int |-> (right_then_left))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def compare_concatenated_order_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((position + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (position + 1)) ”

noncomputable def compare_concatenated_order_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def compare_concatenated_order_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (List Int)) (rows)) = count)) (PreH18 : (((@Zlength Int) (lens)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : (FlatRows flat rows count number_width)) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def compare_concatenated_order_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (intArray.full lengths count lens)
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= (Znth left lens (0 : Int))) ” &&
  “ ((Znth left lens (0 : Int)) <= number_width) ” &&
  “ (1 <= (Znth right lens (0 : Int))) ” &&
  “ ((Znth right lens (0 : Int)) <= number_width) ” &&
  “ (((Znth left lens (0 : Int)) + (Znth right lens (0 : Int))) = ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right (Znth left lens (0 : Int)) (Znth right lens (0 : Int)) (0 : Int)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  TT && emp 
|--
  “ (ConcatCompareLoopState rows lens left right (Znth left lens (0 : Int)) (Znth right lens (0 : Int)) (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int)))) ” &&
  “ ((Znth right lens (0 : Int)) <= number_width) ” &&
  “ (1 <= (Znth right lens (0 : Int))) ” &&
  “ ((Znth left lens (0 : Int)) <= number_width) ” &&
  “ (1 <= (Znth left lens (0 : Int))) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (ConcatCompareLoopState rows lens left right (Znth left lens (0 : Int)) (Znth right lens (0 : Int)) (0 : Int))

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((0 : Int) <= ((Znth left lens (0 : Int)) + (Znth right lens (0 : Int))))

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((Znth right lens (0 : Int)) <= number_width)

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (1 <= (Znth right lens (0 : Int)))

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  ((Znth left lens (0 : Int)) <= number_width)

noncomputable def compare_concatenated_order_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (1 <= (Znth left lens (0 : Int)))

noncomputable def compare_concatenated_order_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position < left_length)) (PreH2 : (position < total_length)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position <= total_length)) (PreH18 : (((@Zlength (List Int)) (rows)) = count)) (PreH19 : (((@Zlength Int) (lens)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : (FlatRows flat rows count number_width)) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= position) ” &&
  “ (position < number_width) ” &&
  “ ((0 : Int) <= ((left * number_width) + position)) ” &&
  “ (((left * number_width) + position) < (count * number_width)) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (right <= INT_MAX) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (right >= INT_MIN) ” &&
  “ (position < left_length) ” &&
  “ (position < total_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position < left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < count)) (PreH23 : ((0 : Int) <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length))) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (((left * number_width) + position) < (count * number_width)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position < left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < count)) (PreH23 : ((0 : Int) <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length))) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (((left * number_width) + position) < (count * number_width))

noncomputable def compare_concatenated_order_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position >= left_length)) (PreH2 : (position < total_length)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position <= total_length)) (PreH18 : (((@Zlength (List Int)) (rows)) = count)) (PreH19 : (((@Zlength Int) (lens)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : (FlatRows flat rows count number_width)) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= (position - left_length)) ” &&
  “ ((position - left_length) < number_width) ” &&
  “ ((0 : Int) <= (((right * number_width) + position) - left_length)) ” &&
  “ ((((right * number_width) + position) - left_length) < (count * number_width)) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left <= INT_MAX) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left >= INT_MIN) ” &&
  “ (position >= left_length) ” &&
  “ (position < total_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "right_then_left" ) )) # Int |->_)
  ** ((( &( "left_then_right" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position >= left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < count)) (PreH23 : ((0 : Int) <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length))) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((((right * number_width) + position) - left_length) < (count * number_width)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position <= INT_MAX)) (PreH2 : (total_length <= INT_MAX)) (PreH3 : (right_length <= INT_MAX)) (PreH4 : (left_length <= INT_MAX)) (PreH5 : (right <= INT_MAX)) (PreH6 : (left <= INT_MAX)) (PreH7 : (number_width <= INT_MAX)) (PreH8 : (position >= INT_MIN)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (left >= INT_MIN)) (PreH14 : (number_width >= INT_MIN)) (PreH15 : (position >= left_length)) (PreH16 : (position < total_length)) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : ((0 : Int) <= left)) (PreH22 : (left < count)) (PreH23 : ((0 : Int) <= right)) (PreH24 : (right < count)) (PreH25 : (1 <= left_length)) (PreH26 : (left_length <= number_width)) (PreH27 : (1 <= right_length)) (PreH28 : (right_length <= number_width)) (PreH29 : (total_length = (left_length + right_length))) (PreH30 : ((0 : Int) <= position)) (PreH31 : (position <= total_length)) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((((right * number_width) + position) - left_length) < (count * number_width))

noncomputable def compare_concatenated_order_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ ((Znth ((left * number_width) + position) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((Znth ((left * number_width) + position) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((Znth ((left * number_width) + position) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))

noncomputable def compare_concatenated_order_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ ((Znth (((right * number_width) + position) - left_length) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((Znth (((right * number_width) + position) - left_length) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((Znth (((right * number_width) + position) - left_length) flat (0 : Int)) = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))

noncomputable def compare_concatenated_order_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (position < right_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (((@Zlength (List Int)) (rows)) = count)) (PreH19 : (((@Zlength Int) (lens)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : (FlatRows flat rows count number_width)) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ ((0 : Int) <= position) ” &&
  “ (position < number_width) ” &&
  “ ((0 : Int) <= ((right * number_width) + position)) ” &&
  “ (((right * number_width) + position) < (count * number_width)) ” &&
  “ (left_then_right <= INT_MAX) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (left <= INT_MAX) ” &&
  “ (left_then_right >= INT_MIN) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (left >= INT_MIN) ” &&
  “ (position < right_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position < right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < count)) (PreH24 : ((0 : Int) <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length))) (PreH31 : ((0 : Int) <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (List Int)) (rows)) = count)) (PreH35 : (((@Zlength Int) (lens)) = count)) (PreH36 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH43 : (FlatRows flat rows count number_width)) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (((right * number_width) + position) < (count * number_width)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position < right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < count)) (PreH24 : ((0 : Int) <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length))) (PreH31 : ((0 : Int) <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (List Int)) (rows)) = count)) (PreH35 : (((@Zlength Int) (lens)) = count)) (PreH36 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH43 : (FlatRows flat rows count number_width)) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (((right * number_width) + position) < (count * number_width))

noncomputable def compare_concatenated_order_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (position >= right_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (((@Zlength (List Int)) (rows)) = count)) (PreH19 : (((@Zlength Int) (lens)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : (FlatRows flat rows count number_width)) (PreH28 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
|--
  “ ((0 : Int) <= (position - right_length)) ” &&
  “ ((position - right_length) < number_width) ” &&
  “ ((0 : Int) <= (((left * number_width) + position) - right_length)) ” &&
  “ ((((left * number_width) + position) - right_length) < (count * number_width)) ” &&
  “ (left_then_right <= INT_MAX) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (right <= INT_MAX) ” &&
  “ (left_then_right >= INT_MIN) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (right >= INT_MIN) ” &&
  “ (position >= right_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "right_length" ) )) # Int |-> (right_length))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "left_length" ) )) # Int |-> (left_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "left_then_right" ) )) # Int |-> (left_then_right))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "right_then_left" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position >= right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < count)) (PreH24 : ((0 : Int) <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length))) (PreH31 : ((0 : Int) <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (List Int)) (rows)) = count)) (PreH35 : (((@Zlength Int) (lens)) = count)) (PreH36 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH43 : (FlatRows flat rows count number_width)) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((((left * number_width) + position) - right_length) < (count * number_width)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : (left_then_right <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (total_length <= INT_MAX)) (PreH4 : (right_length <= INT_MAX)) (PreH5 : (left_length <= INT_MAX)) (PreH6 : (right <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (number_width <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (position >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (right >= INT_MIN)) (PreH15 : (left >= INT_MIN)) (PreH16 : (number_width >= INT_MIN)) (PreH17 : (position >= right_length)) (PreH18 : (1 <= count)) (PreH19 : (count <= 20)) (PreH20 : (1 <= number_width)) (PreH21 : (number_width <= 10)) (PreH22 : ((0 : Int) <= left)) (PreH23 : (left < count)) (PreH24 : ((0 : Int) <= right)) (PreH25 : (right < count)) (PreH26 : (1 <= left_length)) (PreH27 : (left_length <= number_width)) (PreH28 : (1 <= right_length)) (PreH29 : (right_length <= number_width)) (PreH30 : (total_length = (left_length + right_length))) (PreH31 : ((0 : Int) <= position)) (PreH32 : (position < total_length)) (PreH33 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH34 : (((@Zlength (List Int)) (rows)) = count)) (PreH35 : (((@Zlength Int) (lens)) = count)) (PreH36 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH43 : (FlatRows flat rows count number_width)) (PreH44 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((((left * number_width) + position) - right_length) < (count * number_width))

noncomputable def compare_concatenated_order_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ ((Znth ((right * number_width) + position) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((Znth ((right * number_width) + position) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((Znth ((right * number_width) + position) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position)))

noncomputable def compare_concatenated_order_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ ((Znth (((left * number_width) + position) - right_length) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ ((Znth (((left * number_width) + position) - right_length) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position))) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  ((Znth (((left * number_width) + position) - right_length) flat (0 : Int)) = (ConcatRightDigit (rows) (lens) (left) (right) (position)))

noncomputable def compare_concatenated_order_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= (position + 1)) ” &&
  “ ((position + 1) <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length (position + 1)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (ConcatCompareLoopState rows lens left right left_length right_length (position + 1)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right >= right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (ConcatCompareLoopState rows lens left right left_length right_length (position + 1))

noncomputable def compare_concatenated_order_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (List Int)) (rows)) = count)) (PreH18 : (((@Zlength Int) (lens)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : (FlatRows flat rows count number_width)) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (ConcatCompareSignOutcome rows lens left right (0 : Int)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (List Int)) (rows)) = count)) (PreH18 : (((@Zlength Int) (lens)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : (FlatRows flat rows count number_width)) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right (0 : Int)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= total_length)) (PreH17 : (((@Zlength (List Int)) (rows)) = count)) (PreH18 : (((@Zlength Int) (lens)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : (FlatRows flat rows count number_width)) (PreH27 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (ConcatCompareSignOutcome rows lens left right (0 : Int))

noncomputable def compare_concatenated_order_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (ConcatCompareSignOutcome rows lens left right (-1)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right (-1)) ”
  &&  emp
)

noncomputable def compare_concatenated_order_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right < right_then_left)) (PreH2 : (left_then_right <= right_then_left)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left < count)) (PreH9 : ((0 : Int) <= right)) (PreH10 : (right < count)) (PreH11 : (1 <= left_length)) (PreH12 : (left_length <= number_width)) (PreH13 : (1 <= right_length)) (PreH14 : (right_length <= number_width)) (PreH15 : (total_length = (left_length + right_length))) (PreH16 : ((0 : Int) <= position)) (PreH17 : (position < total_length)) (PreH18 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (ConcatCompareSignOutcome rows lens left right (-1))

noncomputable def compare_concatenated_order_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (ConcatCompareSignOutcome rows lens left right 1) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  TT && emp 
|--
  “ (ConcatCompareSignOutcome rows lens left right 1) ”
  &&  emp
)

noncomputable def compare_concatenated_order_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) (right_then_left : Int) ,
forall (PreH1 : (left_then_right > right_then_left)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left < count)) (PreH8 : ((0 : Int) <= right)) (PreH9 : (right < count)) (PreH10 : (1 <= left_length)) (PreH11 : (left_length <= number_width)) (PreH12 : (1 <= right_length)) (PreH13 : (right_length <= number_width)) (PreH14 : (total_length = (left_length + right_length))) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position < total_length)) (PreH17 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH18 : (right_then_left = (ConcatRightDigit (rows) (lens) (left) (right) (position)))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (ConcatCompareSignOutcome rows lens left right 1)

noncomputable def compare_concatenated_order_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ”
  &&  (((lengths + (left * sizeof(INT)))) # Int |-> ((Znth left lens (0 : Int))))
  ** (intArray.missing_i lengths left (0 : Int) count lens)
  ** (intArray.full numbers (count * number_width) flat)

noncomputable def compare_concatenated_order_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= left)) (PreH6 : (left < count)) (PreH7 : ((0 : Int) <= right)) (PreH8 : (right < count)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (FlatRows flat rows count number_width)) ,
  (intArray.full lengths count lens)
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ”
  &&  (((lengths + (right * sizeof(INT)))) # Int |-> ((Znth right lens (0 : Int))))
  ** (intArray.missing_i lengths right (0 : Int) count lens)
  ** (intArray.full numbers (count * number_width) flat)

noncomputable def compare_concatenated_order_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((left * number_width) + position))) (PreH4 : (((left * number_width) + position) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (total_length >= INT_MIN)) (PreH10 : (right_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position < left_length)) (PreH14 : (position < total_length)) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (left < count)) (PreH21 : ((0 : Int) <= right)) (PreH22 : (right < count)) (PreH23 : (1 <= left_length)) (PreH24 : (left_length <= number_width)) (PreH25 : (1 <= right_length)) (PreH26 : (right_length <= number_width)) (PreH27 : (total_length = (left_length + right_length))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= position) ” &&
  “ (position < number_width) ” &&
  “ ((0 : Int) <= ((left * number_width) + position)) ” &&
  “ (((left * number_width) + position) < (count * number_width)) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (right <= INT_MAX) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (right >= INT_MIN) ” &&
  “ (position < left_length) ” &&
  “ (position < total_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (((numbers + (((left * number_width) + position) * sizeof(INT)))) # Int |-> ((Znth ((left * number_width) + position) flat (0 : Int))))
  ** (intArray.missing_i numbers ((left * number_width) + position) (0 : Int) (count * number_width) flat)
  ** (intArray.full lengths count lens)

noncomputable def compare_concatenated_order_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) ,
forall (PreH1 : ((0 : Int) <= (position - left_length))) (PreH2 : ((position - left_length) < number_width)) (PreH3 : ((0 : Int) <= (((right * number_width) + position) - left_length))) (PreH4 : ((((right * number_width) + position) - left_length) < (count * number_width))) (PreH5 : (total_length <= INT_MAX)) (PreH6 : (right_length <= INT_MAX)) (PreH7 : (left <= INT_MAX)) (PreH8 : (total_length >= INT_MIN)) (PreH9 : (right_length >= INT_MIN)) (PreH10 : (left >= INT_MIN)) (PreH11 : (position >= left_length)) (PreH12 : (position < total_length)) (PreH13 : (1 <= count)) (PreH14 : (count <= 20)) (PreH15 : (1 <= number_width)) (PreH16 : (number_width <= 10)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left < count)) (PreH19 : ((0 : Int) <= right)) (PreH20 : (right < count)) (PreH21 : (1 <= left_length)) (PreH22 : (left_length <= number_width)) (PreH23 : (1 <= right_length)) (PreH24 : (right_length <= number_width)) (PreH25 : (total_length = (left_length + right_length))) (PreH26 : ((0 : Int) <= position)) (PreH27 : (position <= total_length)) (PreH28 : (((@Zlength (List Int)) (rows)) = count)) (PreH29 : (((@Zlength Int) (lens)) = count)) (PreH30 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH37 : (FlatRows flat rows count number_width)) (PreH38 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= (position - left_length)) ” &&
  “ ((position - left_length) < number_width) ” &&
  “ ((0 : Int) <= (((right * number_width) + position) - left_length)) ” &&
  “ ((((right * number_width) + position) - left_length) < (count * number_width)) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left <= INT_MAX) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left >= INT_MIN) ” &&
  “ (position >= left_length) ” &&
  “ (position < total_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (((numbers + ((((right * number_width) + position) - left_length) * sizeof(INT)))) # Int |-> ((Znth (((right * number_width) + position) - left_length) flat (0 : Int))))
  ** (intArray.missing_i numbers (((right * number_width) + position) - left_length) (0 : Int) (count * number_width) flat)
  ** (intArray.full lengths count lens)

noncomputable def compare_concatenated_order_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= position)) (PreH2 : (position < number_width)) (PreH3 : ((0 : Int) <= ((right * number_width) + position))) (PreH4 : (((right * number_width) + position) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (right_length <= INT_MAX)) (PreH8 : (left_length <= INT_MAX)) (PreH9 : (left <= INT_MAX)) (PreH10 : (left_then_right >= INT_MIN)) (PreH11 : (total_length >= INT_MIN)) (PreH12 : (right_length >= INT_MIN)) (PreH13 : (left_length >= INT_MIN)) (PreH14 : (left >= INT_MIN)) (PreH15 : (position < right_length)) (PreH16 : (1 <= count)) (PreH17 : (count <= 20)) (PreH18 : (1 <= number_width)) (PreH19 : (number_width <= 10)) (PreH20 : ((0 : Int) <= left)) (PreH21 : (left < count)) (PreH22 : ((0 : Int) <= right)) (PreH23 : (right < count)) (PreH24 : (1 <= left_length)) (PreH25 : (left_length <= number_width)) (PreH26 : (1 <= right_length)) (PreH27 : (right_length <= number_width)) (PreH28 : (total_length = (left_length + right_length))) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position < total_length)) (PreH31 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH32 : (((@Zlength (List Int)) (rows)) = count)) (PreH33 : (((@Zlength Int) (lens)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH41 : (FlatRows flat rows count number_width)) (PreH42 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= position) ” &&
  “ (position < number_width) ” &&
  “ ((0 : Int) <= ((right * number_width) + position)) ” &&
  “ (((right * number_width) + position) < (count * number_width)) ” &&
  “ (left_then_right <= INT_MAX) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (right_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (left <= INT_MAX) ” &&
  “ (left_then_right >= INT_MIN) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (right_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (left >= INT_MIN) ” &&
  “ (position < right_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (((numbers + (((right * number_width) + position) * sizeof(INT)))) # Int |-> ((Znth ((right * number_width) + position) flat (0 : Int))))
  ** (intArray.missing_i numbers ((right * number_width) + position) (0 : Int) (count * number_width) flat)
  ** (intArray.full lengths count lens)

noncomputable def compare_concatenated_order_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (numbers : Int) (lengths : Int) (number_width : Int) (left : Int) (right : Int) (left_length : Int) (right_length : Int) (total_length : Int) (position : Int) (left_then_right : Int) ,
forall (PreH1 : ((0 : Int) <= (position - right_length))) (PreH2 : ((position - right_length) < number_width)) (PreH3 : ((0 : Int) <= (((left * number_width) + position) - right_length))) (PreH4 : ((((left * number_width) + position) - right_length) < (count * number_width))) (PreH5 : (left_then_right <= INT_MAX)) (PreH6 : (total_length <= INT_MAX)) (PreH7 : (left_length <= INT_MAX)) (PreH8 : (right <= INT_MAX)) (PreH9 : (left_then_right >= INT_MIN)) (PreH10 : (total_length >= INT_MIN)) (PreH11 : (left_length >= INT_MIN)) (PreH12 : (right >= INT_MIN)) (PreH13 : (position >= right_length)) (PreH14 : (1 <= count)) (PreH15 : (count <= 20)) (PreH16 : (1 <= number_width)) (PreH17 : (number_width <= 10)) (PreH18 : ((0 : Int) <= left)) (PreH19 : (left < count)) (PreH20 : ((0 : Int) <= right)) (PreH21 : (right < count)) (PreH22 : (1 <= left_length)) (PreH23 : (left_length <= number_width)) (PreH24 : (1 <= right_length)) (PreH25 : (right_length <= number_width)) (PreH26 : (total_length = (left_length + right_length))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (ConcatCompareLoopState rows lens left right left_length right_length position)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= (position - right_length)) ” &&
  “ ((position - right_length) < number_width) ” &&
  “ ((0 : Int) <= (((left * number_width) + position) - right_length)) ” &&
  “ ((((left * number_width) + position) - right_length) < (count * number_width)) ” &&
  “ (left_then_right <= INT_MAX) ” &&
  “ (total_length <= INT_MAX) ” &&
  “ (left_length <= INT_MAX) ” &&
  “ (right <= INT_MAX) ” &&
  “ (left_then_right >= INT_MIN) ” &&
  “ (total_length >= INT_MIN) ” &&
  “ (left_length >= INT_MIN) ” &&
  “ (right >= INT_MIN) ” &&
  “ (position >= right_length) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < count) ” &&
  “ ((0 : Int) <= right) ” &&
  “ (right < count) ” &&
  “ (1 <= left_length) ” &&
  “ (left_length <= number_width) ” &&
  “ (1 <= right_length) ” &&
  “ (right_length <= number_width) ” &&
  “ (total_length = (left_length + right_length)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_then_right = (ConcatLeftDigit (rows) (lens) (left) (right) (position))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (ConcatCompareLoopState rows lens left right left_length right_length position) ”
  &&  (((numbers + ((((left * number_width) + position) - right_length) * sizeof(INT)))) # Int |-> ((Znth (((left * number_width) + position) - right_length) flat (0 : Int))))
  ** (intArray.missing_i numbers (((left * number_width) + position) - right_length) (0 : Int) (count * number_width) flat)
  ** (intArray.full lengths count lens)

noncomputable def concatenating_numbers_dp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl 1 count) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 count)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (count <= 31) ” &&
  “ ((0 : Int) <= count) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl 1 count) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 count)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (count <= 31) ” &&
  “ ((0 : Int) <= count) ”
)

noncomputable def concatenating_numbers_dp_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl 1 count) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 count)) ”

noncomputable def concatenating_numbers_dp_safety_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (count <= 31) ”

noncomputable def concatenating_numbers_dp_safety_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= count) ”

noncomputable def concatenating_numbers_dp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |-> ((Z.shiftl 1 count)))
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |-> ((Z.shiftl 1 count)))
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def concatenating_numbers_dp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "state_count" ) )) # Int |-> ((Z.shiftl 1 count)))
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  ((( &( "mask" ) )) # Int |->_)
  ** (((( &( "best_first" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 1048576)
  ** ((( &( "state_count" ) )) # Int |-> ((Z.shiftl 1 count)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((( &( "bit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((( &( "bit_value" ) )) # Int |->_)
  ** ((( &( "bit" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit <= count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value <= state_count)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = mask)) (PreH25 : (DPTablePrefix rows lens count mask choices)) (PreH26 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((bit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bit + 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl bit_value 1) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl bit_value 1)) ” &&
  “ ((0 : Int) <= bit_value) ” &&
  “ (1 <= 31) ” &&
  “ ((0 : Int) <= 1) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl bit_value 1) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl bit_value 1)) ” &&
  “ ((0 : Int) <= bit_value) ” &&
  “ (1 <= 31) ” &&
  “ ((0 : Int) <= 1) ”
)

noncomputable def concatenating_numbers_dp_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((Z.shiftl bit_value 1) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl bit_value 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= bit_value) ”

noncomputable def concatenating_numbers_dp_safety_wit_12_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= 31) ”

noncomputable def concatenating_numbers_dp_safety_wit_12_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> ((bit + 1)))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < count)) (PreH12 : ((0 : Int) <= rest)) (PreH13 : (rest < mask)) (PreH14 : (((@Zlength Int) (choices)) = mask)) (PreH15 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH16 : (rest = (0 : Int))) (PreH17 : (previous_best = (-1))) (PreH18 : (((@Zlength (List Int)) (rows)) = count)) (PreH19 : (((@Zlength Int) (lens)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : (FlatRows flat rows count number_width)) (PreH28 : (DPTablePrefix rows lens count mask choices)) (PreH29 : (SelectedBitState mask count bit bit_value rest)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < count)) (PreH12 : ((0 : Int) <= rest)) (PreH13 : (rest < mask)) (PreH14 : (((@Zlength Int) (choices)) = mask)) (PreH15 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH16 : (1 <= rest)) (PreH17 : ((0 : Int) <= previous_best)) (PreH18 : (previous_best < count)) (PreH19 : (BestIndexForMask rows lens count rest previous_best)) (PreH20 : (((@Zlength (List Int)) (rows)) = count)) (PreH21 : (((@Zlength Int) (lens)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : (FlatRows flat rows count number_width)) (PreH30 : (DPTablePrefix rows lens count mask choices)) (PreH31 : (SelectedBitState mask count bit bit_value rest)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best >= (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ False ”

noncomputable def concatenating_numbers_dp_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (1 <= rest)) (PreH18 : ((0 : Int) <= previous_best)) (PreH19 : (previous_best < count)) (PreH20 : (BestIndexForMask rows lens count rest previous_best)) (PreH21 : (((@Zlength (List Int)) (rows)) = count)) (PreH22 : (((@Zlength Int) (lens)) = count)) (PreH23 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : (FlatRows flat rows count number_width)) (PreH31 : (DPTablePrefix rows lens count mask choices)) (PreH32 : (SelectedBitState mask count bit bit_value rest)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ False ”

noncomputable def concatenating_numbers_dp_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH2 : (previous_best >= (0 : Int))) (PreH3 : (state_count = (Z.shiftl (1) (count)))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (1 <= (sum (lens)))) (PreH9 : ((sum (lens)) <= 200)) (PreH10 : (1 <= mask)) (PreH11 : (mask < state_count)) (PreH12 : ((0 : Int) <= bit)) (PreH13 : (bit < count)) (PreH14 : ((0 : Int) <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength Int) (choices)) = mask)) (PreH17 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH18 : (1 <= rest)) (PreH19 : ((0 : Int) <= previous_best)) (PreH20 : (previous_best < count)) (PreH21 : (BestIndexForMask rows lens count rest previous_best)) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count mask choices)) (PreH33 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (List Int)) (rows)) = count)) (PreH11 : (((@Zlength Int) (lens)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : (FlatRows flat rows count number_width)) (PreH20 : (((@Zlength Int) (choices)) = (mask + 1))) (PreH21 : (DPTablePrefix rows lens count (mask + 1) choices)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((mask + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mask + 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (List Int)) (rows)) = count)) (PreH11 : (((@Zlength Int) (lens)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : (FlatRows flat rows count number_width)) (PreH20 : (((@Zlength Int) (choices)) = (mask + 1))) (PreH21 : (DPTablePrefix rows lens count (mask + 1) choices)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((( &( "mask" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((state_count - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (state_count - 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((( &( "mask" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((( &( "result_length" ) )) # Int |->_)
  ** ((( &( "mask" ) )) # Int |-> ((state_count - 1)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (result_length = ((@Zlength Int) (output)))) (PreH11 : ((0 : Int) <= result_length)) (PreH12 : (result_length <= (sum (lens)))) (PreH13 : (((@Zlength (List Int)) (rows)) = count)) (PreH14 : (((@Zlength Int) (lens)) = count)) (PreH15 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : (FlatRows flat rows count number_width)) (PreH23 : (((@Zlength Int) (choices)) = state_count)) (PreH24 : (DPTablePrefix rows lens count state_count choices)) (PreH25 : (GreedyOutputPrefix rows lens count mask output)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  ((( &( "position" ) )) # Int |->_)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** ((( &( "first" ) )) # Int |-> ((Znth mask choices (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_dp_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (((first * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((first * number_width) + position)) ”

noncomputable def concatenating_numbers_dp_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((first * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (first * number_width)) ”

noncomputable def concatenating_numbers_dp_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((first * number_width) + position) flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
|--
  “ ((result_length + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result_length + 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((first * number_width) + position) flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((first * number_width) + position) flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> ((result_length + 1)))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
|--
  “ ((position + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (position + 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((first * number_width) + position) flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> ((result_length + 1)))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((Z.shiftl 1 first) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 first)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (first <= 31) ” &&
  “ ((0 : Int) <= first) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((Z.shiftl 1 first) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 first)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (first <= 31) ” &&
  “ ((0 : Int) <= first) ”
)

noncomputable def concatenating_numbers_dp_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((Z.shiftl 1 first) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def concatenating_numbers_dp_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 first)) ”

noncomputable def concatenating_numbers_dp_safety_wit_32_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= 1) ”

noncomputable def concatenating_numbers_dp_safety_wit_32_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (first <= 31) ”

noncomputable def concatenating_numbers_dp_safety_wit_32_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= first) ”

noncomputable def concatenating_numbers_dp_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_dp_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (((( &( "best_first" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 1048576)
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices : (List Int),
  “ ((Z.shiftl 1 count) = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (Z.shiftl 1 count)) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices)) = 1) ” &&
  “ (DPTablePrefix rows lens count 1 choices) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) 1 choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 (Z.shiftl 1 count))
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) ,
forall (PreH1 : ((-1) <= INT_MAX)) (PreH2 : ((-1) >= INT_MIN)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (2 <= (Z.shiftl (1) (count)))) (PreH8 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (flat = ((@List.flatten Int) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (((( &( "best_first" ) ) + ((0 : Int) * sizeof(INT)))) # Int |-> ((-1)))
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 1048576)
  ** (intArray2.full numbers count number_width rows)
|--
  EX choices : (List Int),
  “ ((Z.shiftl 1 count) = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (Z.shiftl 1 count)) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices)) = 1) ” &&
  “ (DPTablePrefix rows lens count 1 choices) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) 1 choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 (Z.shiftl 1 count))
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
)

noncomputable def concatenating_numbers_dp_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = mask) ” &&
  “ (DPTablePrefix rows lens count mask choices_2) ” &&
  “ (BitScanState mask count (0 : Int) 1) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  TT && emp 
|--
  “ (BitScanState mask count (0 : Int) 1) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask < state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  (BitScanState mask count (0 : Int) 1)

noncomputable def concatenating_numbers_dp_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= (bit + 1)) ” &&
  “ ((bit + 1) <= count) ” &&
  “ (1 <= (Z.shiftl bit_value 1)) ” &&
  “ ((Z.shiftl bit_value 1) <= state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = mask) ” &&
  “ (DPTablePrefix rows lens count mask choices_2) ” &&
  “ (BitScanState mask count (bit + 1) (Z.shiftl bit_value 1)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  TT && emp 
|--
  “ (BitScanState mask count (bit + 1) (Z.shiftl bit_value 1)) ” &&
  “ ((Z.shiftl bit_value 1) <= state_count) ” &&
  “ (1 <= (Z.shiftl bit_value 1)) ” &&
  “ ((bit + 1) <= count) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (BitScanState mask count (bit + 1) (Z.shiftl bit_value 1))

noncomputable def concatenating_numbers_dp_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((Z.shiftl bit_value 1) <= state_count)

noncomputable def concatenating_numbers_dp_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (1 <= (Z.shiftl bit_value 1))

noncomputable def concatenating_numbers_dp_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((bit + 1) <= count)

noncomputable def concatenating_numbers_dp_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ (1 <= bit_value) ” &&
  “ (bit_value < state_count) ” &&
  “ ((0 : Int) <= (Z.lxor mask bit_value)) ” &&
  “ ((Z.lxor mask bit_value) < mask) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = mask) ” &&
  “ (DPTablePrefix rows lens count mask choices_2) ” &&
  “ (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value)) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  TT && emp 
|--
  “ (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value)) ” &&
  “ ((Z.lxor mask bit_value) < mask) ” &&
  “ ((0 : Int) <= (Z.lxor mask bit_value)) ” &&
  “ (bit_value < state_count) ” &&
  “ (bit < count) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (SelectedBitState mask count bit bit_value (Z.lxor mask bit_value))

noncomputable def concatenating_numbers_dp_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((Z.lxor mask bit_value) < mask)

noncomputable def concatenating_numbers_dp_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  ((0 : Int) <= (Z.lxor mask bit_value))

noncomputable def concatenating_numbers_dp_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (bit_value < state_count)

noncomputable def concatenating_numbers_dp_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) ,
forall (PreH1 : ((Z.land mask bit_value) ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit <= count)) (PreH13 : (1 <= bit_value)) (PreH14 : (bit_value <= state_count)) (PreH15 : (((@Zlength (List Int)) (rows)) = count)) (PreH16 : (((@Zlength Int) (lens)) = count)) (PreH17 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : (FlatRows flat rows count number_width)) (PreH25 : (((@Zlength Int) (choices)) = mask)) (PreH26 : (DPTablePrefix rows lens count mask choices)) (PreH27 : (BitScanState mask count bit bit_value)) ,
  (bit < count)

noncomputable def concatenating_numbers_dp_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) (rest : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value < state_count)) (PreH14 : ((0 : Int) <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength (List Int)) (rows)) = count)) (PreH17 : (((@Zlength Int) (lens)) = count)) (PreH18 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : (FlatRows flat rows count number_width)) (PreH26 : (((@Zlength Int) (choices)) = mask)) (PreH27 : (DPTablePrefix rows lens count mask choices)) (PreH28 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  (EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices_2)) = mask) ” &&
  “ ((Znth (rest - (0 : Int)) choices (0 : Int)) = ((@Znth Int) (rest) (choices_2) ((0 : Int)))) ” &&
  “ (rest = (0 : Int)) ” &&
  “ ((Znth (rest - (0 : Int)) choices (0 : Int)) = (-1)) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices_2) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens))))
  ||
  (EX choices_3 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices_3)) = mask) ” &&
  “ ((Znth (rest - (0 : Int)) choices (0 : Int)) = ((@Znth Int) (rest) (choices_3) ((0 : Int)))) ” &&
  “ (1 <= rest) ” &&
  “ ((0 : Int) <= (Znth (rest - (0 : Int)) choices (0 : Int))) ” &&
  “ ((Znth (rest - (0 : Int)) choices (0 : Int)) < count) ” &&
  “ (BestIndexForMask rows lens count rest (Znth (rest - (0 : Int)) choices (0 : Int))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices_3) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices_3)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens))))

noncomputable def concatenating_numbers_dp_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) (choices ++ (bit :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = (mask + 1)) ” &&
  “ (DPTablePrefix rows lens count (mask + 1) choices_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
  ** ((( &( "bit" ) )) # Int |->_)
  ** ((( &( "bit_value" ) )) # Int |->_)
  ** ((( &( "rest" ) )) # Int |->_)
  ** ((( &( "previous_best" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1) (choices ++ (bit :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((choices ++ (bit :: (@List.nil Int))))) = (mask + 1)) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  (DPTablePrefix rows lens count (mask + 1) (choices ++ (bit :: (@List.nil Int))))

noncomputable def concatenating_numbers_dp_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  (((@Zlength Int) ((choices ++ (bit :: (@List.nil Int))))) = (mask + 1))

noncomputable def concatenating_numbers_dp_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) (choices ++ (bit :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = (mask + 1)) ” &&
  “ (DPTablePrefix rows lens count (mask + 1) choices_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
  ** ((( &( "bit" ) )) # Int |->_)
  ** ((( &( "bit_value" ) )) # Int |->_)
  ** ((( &( "rest" ) )) # Int |->_)
  ** ((( &( "previous_best" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1) (choices ++ (bit :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((choices ++ (bit :: (@List.nil Int))))) = (mask + 1)) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (DPTablePrefix rows lens count (mask + 1) (choices ++ (bit :: (@List.nil Int))))

noncomputable def concatenating_numbers_dp_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (((@Zlength Int) ((choices ++ (bit :: (@List.nil Int))))) = (mask + 1))

noncomputable def concatenating_numbers_dp_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) (choices ++ (previous_best :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "rest" ) )) # Int |-> (rest))
  ** ((( &( "previous_best" ) )) # Int |-> (previous_best))
  ** ((( &( "bit_value" ) )) # Int |-> (bit_value))
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = (mask + 1)) ” &&
  “ (DPTablePrefix rows lens count (mask + 1) choices_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
  ** ((( &( "bit" ) )) # Int |->_)
  ** ((( &( "bit_value" ) )) # Int |->_)
  ** ((( &( "rest" ) )) # Int |->_)
  ** ((( &( "previous_best" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  TT && emp 
|--
  “ (DPTablePrefix rows lens count (mask + 1) (choices ++ (previous_best :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((choices ++ (previous_best :: (@List.nil Int))))) = (mask + 1)) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_6_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (DPTablePrefix rows lens count (mask + 1) (choices ++ (previous_best :: (@List.nil Int))))

noncomputable def concatenating_numbers_dp_entail_wit_6_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (((@Zlength Int) ((choices ++ (previous_best :: (@List.nil Int))))) = (mask + 1))

noncomputable def concatenating_numbers_dp_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength (List Int)) (rows)) = count)) (PreH11 : (((@Zlength Int) (lens)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : (FlatRows flat rows count number_width)) (PreH20 : (((@Zlength Int) (choices)) = (mask + 1))) (PreH21 : (DPTablePrefix rows lens count (mask + 1) choices)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= (mask + 1)) ” &&
  “ ((mask + 1) <= state_count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = (mask + 1)) ” &&
  “ (DPTablePrefix rows lens count (mask + 1) choices_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) (mask + 1) choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX choices_2 : (List Int), EX output : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= (state_count - 1)) ” &&
  “ ((state_count - 1) < state_count) ” &&
  “ ((0 : Int) = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = state_count) ” &&
  “ (DPTablePrefix rows lens count state_count choices_2) ” &&
  “ (GreedyOutputPrefix rows lens count (state_count - 1) output) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) (0 : Int) output)
  ** (intArray.undef_seg result (0 : Int) (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  TT && emp 
|--
  “ (GreedyOutputPrefix rows lens count (state_count - 1) (@List.nil Int)) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  (GreedyOutputPrefix rows lens count (state_count - 1) (@List.nil Int))

noncomputable def concatenating_numbers_dp_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  (DPTablePrefix rows lens count state_count choices)

noncomputable def concatenating_numbers_dp_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (state_count : Int) (mask : Int) ,
forall (PreH1 : (mask >= state_count)) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask <= state_count)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH20 : (FlatRows flat rows count number_width)) (PreH21 : (((@Zlength Int) (choices)) = mask)) (PreH22 : (DPTablePrefix rows lens count mask choices)) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def concatenating_numbers_dp_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX choices_2 : (List Int), EX prior : (List Int), EX output_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices_2)) = state_count) ” &&
  “ ((Znth mask choices (0 : Int)) = ((@Znth Int) (mask) (choices_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth mask choices (0 : Int))) ” &&
  “ ((Znth mask choices (0 : Int)) < count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int))) <= number_width) ” &&
  “ (result_length = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ ((result_length + (((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int))) - (0 : Int))) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices_2) ” &&
  “ (BestIndexForMask rows lens count mask (Znth mask choices (0 : Int))) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior) ” &&
  “ (AppendRowPrefix rows lens prior (Znth mask choices (0 : Int)) (0 : Int) output_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output_2)
  ** (intArray.undef_seg result result_length (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  TT && emp 
|--
  EX prior : (List Int),
  “ (1 <= mask) ” &&
  “ ((Znth mask choices (0 : Int)) = ((@Znth Int) (mask) (choices) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth mask choices (0 : Int))) ” &&
  “ ((Znth mask choices (0 : Int)) < ((@Zlength (List Int)) (rows))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int))) <= number_width) ” &&
  “ ((((@Zlength Int) (output)) + (((@Znth Int) ((Znth mask choices (0 : Int))) (lens) ((0 : Int))) - (0 : Int))) <= (sum (lens))) ” &&
  “ (BestIndexForMask rows lens ((@Zlength (List Int)) (rows)) mask (Znth mask choices (0 : Int))) ” &&
  “ (GreedyOutputPrefix rows lens ((@Zlength (List Int)) (rows)) mask prior) ” &&
  “ (AppendRowPrefix rows lens prior (Znth mask choices (0 : Int)) (0 : Int) output) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position < (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= ((first * number_width) + position)) ” &&
  “ (((first * number_width) + position) < (count * number_width)) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length < (sum (lens))) ” &&
  “ (mask <= INT_MAX) ” &&
  “ (state_count <= INT_MAX) ” &&
  “ (mask >= INT_MIN) ” &&
  “ (state_count >= INT_MIN) ” &&
  “ (position < (Znth first lens (0 : Int))) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices)) = state_count) ” &&
  “ (first = ((@Znth Int) (mask) (choices) ((0 : Int)))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < count) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ (BestIndexForMask rows lens count mask first) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior) ” &&
  “ (AppendRowPrefix rows lens prior first position output) ”
  &&  ((( &( "first" ) )) # Int |-> (first))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full lengths count lens)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (result_length <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (first <= INT_MAX)) (PreH4 : (mask <= INT_MAX)) (PreH5 : (state_count <= INT_MAX)) (PreH6 : (number_width <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (result_length >= INT_MIN)) (PreH9 : (position >= INT_MIN)) (PreH10 : (first >= INT_MIN)) (PreH11 : (mask >= INT_MIN)) (PreH12 : (state_count >= INT_MIN)) (PreH13 : (number_width >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (position < (Znth first lens (0 : Int)))) (PreH16 : (state_count = (Z.shiftl (1) (count)))) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (1 <= (sum (lens)))) (PreH22 : ((sum (lens)) <= 200)) (PreH23 : (1 <= mask)) (PreH24 : (mask < state_count)) (PreH25 : (((@Zlength Int) (choices)) = state_count)) (PreH26 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH27 : ((0 : Int) <= first)) (PreH28 : (first < count)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH31 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH32 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH33 : (result_length = ((@Zlength Int) (output)))) (PreH34 : ((0 : Int) <= result_length)) (PreH35 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH36 : (((@Zlength (List Int)) (rows)) = count)) (PreH37 : (((@Zlength Int) (lens)) = count)) (PreH38 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH45 : (FlatRows flat rows count number_width)) (PreH46 : (DPTablePrefix rows lens count state_count choices)) (PreH47 : (BestIndexForMask rows lens count mask first)) (PreH48 : (GreedyOutputPrefix rows lens count mask prior)) (PreH49 : (AppendRowPrefix rows lens prior first position output)) ,
  TT && emp 
|--
  “ (((first * number_width) + position) < (count * number_width)) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (result_length <= INT_MAX)) (PreH2 : (position <= INT_MAX)) (PreH3 : (first <= INT_MAX)) (PreH4 : (mask <= INT_MAX)) (PreH5 : (state_count <= INT_MAX)) (PreH6 : (number_width <= INT_MAX)) (PreH7 : (count <= INT_MAX)) (PreH8 : (result_length >= INT_MIN)) (PreH9 : (position >= INT_MIN)) (PreH10 : (first >= INT_MIN)) (PreH11 : (mask >= INT_MIN)) (PreH12 : (state_count >= INT_MIN)) (PreH13 : (number_width >= INT_MIN)) (PreH14 : (count >= INT_MIN)) (PreH15 : (position < (Znth first lens (0 : Int)))) (PreH16 : (state_count = (Z.shiftl (1) (count)))) (PreH17 : (1 <= count)) (PreH18 : (count <= 20)) (PreH19 : (1 <= number_width)) (PreH20 : (number_width <= 10)) (PreH21 : (1 <= (sum (lens)))) (PreH22 : ((sum (lens)) <= 200)) (PreH23 : (1 <= mask)) (PreH24 : (mask < state_count)) (PreH25 : (((@Zlength Int) (choices)) = state_count)) (PreH26 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH27 : ((0 : Int) <= first)) (PreH28 : (first < count)) (PreH29 : ((0 : Int) <= position)) (PreH30 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH31 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH32 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH33 : (result_length = ((@Zlength Int) (output)))) (PreH34 : ((0 : Int) <= result_length)) (PreH35 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH36 : (((@Zlength (List Int)) (rows)) = count)) (PreH37 : (((@Zlength Int) (lens)) = count)) (PreH38 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH45 : (FlatRows flat rows count number_width)) (PreH46 : (DPTablePrefix rows lens count state_count choices)) (PreH47 : (BestIndexForMask rows lens count mask first)) (PreH48 : (GreedyOutputPrefix rows lens count mask prior)) (PreH49 : (AppendRowPrefix rows lens prior first position output)) ,
  (((first * number_width) + position) < (count * number_width))

noncomputable def concatenating_numbers_dp_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((first * number_width) + position) flat (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
|--
  EX choices_2 : (List Int), EX prior_2 : (List Int), EX output_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices_2)) = state_count) ” &&
  “ (first = ((@Znth Int) (mask) (choices_2) ((0 : Int)))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < count) ” &&
  “ ((0 : Int) <= (position + 1)) ” &&
  “ ((position + 1) <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width) ” &&
  “ ((result_length + 1) = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= (result_length + 1)) ” &&
  “ (((result_length + 1) + (((@Znth Int) (first) (lens) ((0 : Int))) - (position + 1))) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices_2) ” &&
  “ (BestIndexForMask rows lens count mask first) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior_2) ” &&
  “ (AppendRowPrefix rows lens prior_2 first (position + 1) output_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) (result_length + 1) output_2)
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  TT && emp 
|--
  EX prior_2 : (List Int),
  “ ((0 : Int) <= (position + 1)) ” &&
  “ ((position + 1) <= ((@Znth Int) (((@Znth Int) (mask) (choices) ((0 : Int)))) (lens) ((0 : Int)))) ” &&
  “ ((((@Zlength Int) (output)) + 1) = ((@Zlength Int) ((output ++ ((Znth ((((@Znth Int) (mask) (choices) ((0 : Int))) * number_width) + position) flat (0 : Int)) :: (@List.nil Int)))))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (output)) + 1)) ” &&
  “ (((((@Zlength Int) (output)) + 1) + (((@Znth Int) (((@Znth Int) (mask) (choices) ((0 : Int)))) (lens) ((0 : Int))) - (position + 1))) <= (sum (lens))) ” &&
  “ (GreedyOutputPrefix rows lens ((@Zlength (List Int)) (rows)) mask prior_2) ” &&
  “ (AppendRowPrefix rows lens prior_2 ((@Znth Int) (mask) (choices) ((0 : Int))) (position + 1) (output ++ ((Znth ((((@Znth Int) (mask) (choices) ((0 : Int))) * number_width) + position) flat (0 : Int)) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX choices_2 : (List Int), EX output_2 : (List Int),
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= (Z.lxor mask (Z.shiftl 1 first))) ” &&
  “ ((Z.lxor mask (Z.shiftl 1 first)) < state_count) ” &&
  “ (result_length = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices_2)) = state_count) ” &&
  “ (DPTablePrefix rows lens count state_count choices_2) ” &&
  “ (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output_2) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices_2)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output_2)
  ** (intArray.undef_seg result result_length (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  TT && emp 
|--
  “ (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output) ” &&
  “ ((Z.lxor mask (Z.shiftl 1 first)) < state_count) ” &&
  “ ((0 : Int) <= (Z.lxor mask (Z.shiftl 1 first))) ”
  &&  emp
)

noncomputable def concatenating_numbers_dp_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  (GreedyOutputPrefix rows lens count (Z.lxor mask (Z.shiftl 1 first)) output)

noncomputable def concatenating_numbers_dp_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  ((Z.lxor mask (Z.shiftl 1 first)) < state_count)

noncomputable def concatenating_numbers_dp_entail_wit_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (position >= (Znth first lens (0 : Int)))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (((@Zlength Int) (choices)) = state_count)) (PreH12 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH13 : ((0 : Int) <= first)) (PreH14 : (first < count)) (PreH15 : ((0 : Int) <= position)) (PreH16 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH18 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH19 : (result_length = ((@Zlength Int) (output)))) (PreH20 : ((0 : Int) <= result_length)) (PreH21 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH22 : (((@Zlength (List Int)) (rows)) = count)) (PreH23 : (((@Zlength Int) (lens)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : (FlatRows flat rows count number_width)) (PreH32 : (DPTablePrefix rows lens count state_count choices)) (PreH33 : (BestIndexForMask rows lens count mask first)) (PreH34 : (GreedyOutputPrefix rows lens count mask prior)) (PreH35 : (AppendRowPrefix rows lens prior first position output)) ,
  ((0 : Int) <= (Z.lxor mask (Z.shiftl 1 first)))

noncomputable def concatenating_numbers_dp_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  ((( &( "state_count" ) )) # Int |-> (state_count))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX output_2 : (List Int),
  “ (LargestConcatenation rows lens output_2) ”
  &&  (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.full result (sum (lens)) output_2)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** ((( &( "state_count" ) )) # Int |->_)
  ** ((( &( "mask" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask = (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX output_2 : (List Int),
  “ (LargestConcatenation rows lens output_2) ”
  &&  (intArray2.full numbers count number_width rows)
  ** (intArray.full result (sum (lens)) output_2)
  ** (intArray.undef_full ( &( "best_first" ) ) 1048576)
)

noncomputable def concatenating_numbers_dp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (output : (List Int)) ,
forall (PreH1 : (LargestConcatenation rows lens output)) ,
  (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.full result (sum (lens)) output)
|--
  EX output_2 : (List Int),
  “ (result = result) ” &&
  “ (LargestConcatenation rows lens output_2) ”
  &&  (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.full result (sum (lens)) output_2)

noncomputable def concatenating_numbers_dp_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (2 <= (Z.shiftl (1) (count)))) (PreH6 : ((Z.shiftl (1) (count)) <= 1048576)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (((@Zlength (List Int)) (rows)) = count)) (PreH10 : (((@Zlength Int) (lens)) = count)) (PreH11 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH18 : (flat = ((@List.flatten Int) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (intArray.undef_full ( &( "best_first" ) ) 1048576)
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (2 <= (Z.shiftl (1) (count))) ” &&
  “ ((Z.shiftl (1) (count)) <= 1048576) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (flat = ((@List.flatten Int) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens))) ”
  &&  (((( &( "best_first" ) ) + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "best_first" ) ) 1 1048576)
  ** (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (bit_value : Int) (rest : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < count)) (PreH12 : (1 <= bit_value)) (PreH13 : (bit_value < state_count)) (PreH14 : ((0 : Int) <= rest)) (PreH15 : (rest < mask)) (PreH16 : (((@Zlength (List Int)) (rows)) = count)) (PreH17 : (((@Zlength Int) (lens)) = count)) (PreH18 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH25 : (FlatRows flat rows count number_width)) (PreH26 : (((@Zlength Int) (choices)) = mask)) (PreH27 : (DPTablePrefix rows lens count mask choices)) (PreH28 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ (1 <= bit_value) ” &&
  “ (bit_value < state_count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices)) = mask) ” &&
  “ (DPTablePrefix rows lens count mask choices) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (((( &( "best_first" ) ) + (rest * sizeof(INT)))) # Int |-> ((Znth (rest - (0 : Int)) choices (0 : Int))))
  ** (intArray.missing_i ( &( "best_first" ) ) rest (0 : Int) mask choices)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best >= (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (1 <= rest)) (PreH18 : ((0 : Int) <= previous_best)) (PreH19 : (previous_best < count)) (PreH20 : (BestIndexForMask rows lens count rest previous_best)) (PreH21 : (((@Zlength (List Int)) (rows)) = count)) (PreH22 : (((@Zlength Int) (lens)) = count)) (PreH23 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : (FlatRows flat rows count number_width)) (PreH31 : (DPTablePrefix rows lens count mask choices)) (PreH32 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= previous_best) ” &&
  “ (previous_best < count) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (previous_best >= (0 : Int)) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices)) = mask) ” &&
  “ (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int)))) ” &&
  “ (1 <= rest) ” &&
  “ ((0 : Int) <= previous_best) ” &&
  “ (previous_best < count) ” &&
  “ (BestIndexForMask rows lens count rest previous_best) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) ,
forall (PreH1 : (previous_best < (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : (1 <= mask)) (PreH10 : (mask < state_count)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < count)) (PreH13 : ((0 : Int) <= rest)) (PreH14 : (rest < mask)) (PreH15 : (((@Zlength Int) (choices)) = mask)) (PreH16 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH17 : (rest = (0 : Int))) (PreH18 : (previous_best = (-1))) (PreH19 : (((@Zlength (List Int)) (rows)) = count)) (PreH20 : (((@Zlength Int) (lens)) = count)) (PreH21 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH28 : (FlatRows flat rows count number_width)) (PreH29 : (DPTablePrefix rows lens count mask choices)) (PreH30 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (previous_best < (0 : Int)) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices)) = mask) ” &&
  “ (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int)))) ” &&
  “ (rest = (0 : Int)) ” &&
  “ (previous_best = (-1)) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (retval > (0 : Int)) ” &&
  “ (ConcatCompareSignOutcome rows lens bit previous_best retval) ” &&
  “ (previous_best >= (0 : Int)) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices)) = mask) ” &&
  “ (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int)))) ” &&
  “ (1 <= rest) ” &&
  “ ((0 : Int) <= previous_best) ” &&
  “ (previous_best < count) ” &&
  “ (BestIndexForMask rows lens count rest previous_best) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (state_count : Int) (mask : Int) (bit : Int) (rest : Int) (previous_best : Int) (bit_value : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (ConcatCompareSignOutcome rows lens bit previous_best retval)) (PreH3 : (previous_best >= (0 : Int))) (PreH4 : (state_count = (Z.shiftl (1) (count)))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (1 <= mask)) (PreH12 : (mask < state_count)) (PreH13 : ((0 : Int) <= bit)) (PreH14 : (bit < count)) (PreH15 : ((0 : Int) <= rest)) (PreH16 : (rest < mask)) (PreH17 : (((@Zlength Int) (choices)) = mask)) (PreH18 : (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int))))) (PreH19 : (1 <= rest)) (PreH20 : ((0 : Int) <= previous_best)) (PreH21 : (previous_best < count)) (PreH22 : (BestIndexForMask rows lens count rest previous_best)) (PreH23 : (((@Zlength (List Int)) (rows)) = count)) (PreH24 : (((@Zlength Int) (lens)) = count)) (PreH25 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH32 : (FlatRows flat rows count number_width)) (PreH33 : (DPTablePrefix rows lens count mask choices)) (PreH34 : (SelectedBitState mask count bit bit_value rest)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) mask state_count)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (retval <= (0 : Int)) ” &&
  “ (ConcatCompareSignOutcome rows lens bit previous_best retval) ” &&
  “ (previous_best >= (0 : Int)) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < count) ” &&
  “ ((0 : Int) <= rest) ” &&
  “ (rest < mask) ” &&
  “ (((@Zlength Int) (choices)) = mask) ” &&
  “ (previous_best = ((@Znth Int) (rest) (choices) ((0 : Int)))) ” &&
  “ (1 <= rest) ” &&
  “ ((0 : Int) <= previous_best) ” &&
  “ (previous_best < count) ” &&
  “ (BestIndexForMask rows lens count rest previous_best) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count mask choices) ” &&
  “ (SelectedBitState mask count bit bit_value rest) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "best_first" ) ) (mask + 1) state_count)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.seg ( &( "best_first" ) ) (0 : Int) mask choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (result_length : Int) ,
forall (PreH1 : (mask ≠ (0 : Int))) (PreH2 : (state_count = (Z.shiftl (1) (count)))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : (1 <= (sum (lens)))) (PreH8 : ((sum (lens)) <= 200)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < state_count)) (PreH11 : (result_length = ((@Zlength Int) (output)))) (PreH12 : ((0 : Int) <= result_length)) (PreH13 : (result_length <= (sum (lens)))) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH23 : (FlatRows flat rows count number_width)) (PreH24 : (((@Zlength Int) (choices)) = state_count)) (PreH25 : (DPTablePrefix rows lens count state_count choices)) (PreH26 : (GreedyOutputPrefix rows lens count mask output)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (mask ≠ (0 : Int)) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (((@Zlength Int) (choices)) = state_count) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ (GreedyOutputPrefix rows lens count mask output) ”
  &&  (((( &( "best_first" ) ) + (mask * sizeof(INT)))) # Int |-> ((Znth mask choices (0 : Int))))
  ** (intArray.missing_i ( &( "best_first" ) ) mask (0 : Int) state_count choices)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : (state_count = (Z.shiftl (1) (count)))) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (1 <= mask)) (PreH9 : (mask < state_count)) (PreH10 : (((@Zlength Int) (choices)) = state_count)) (PreH11 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH12 : ((0 : Int) <= first)) (PreH13 : (first < count)) (PreH14 : ((0 : Int) <= position)) (PreH15 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH16 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH17 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH18 : (result_length = ((@Zlength Int) (output)))) (PreH19 : ((0 : Int) <= result_length)) (PreH20 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH21 : (((@Zlength (List Int)) (rows)) = count)) (PreH22 : (((@Zlength Int) (lens)) = count)) (PreH23 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH30 : (FlatRows flat rows count number_width)) (PreH31 : (DPTablePrefix rows lens count state_count choices)) (PreH32 : (BestIndexForMask rows lens count mask first)) (PreH33 : (GreedyOutputPrefix rows lens count mask prior)) (PreH34 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices)) = state_count) ” &&
  “ (first = ((@Znth Int) (mask) (choices) ((0 : Int)))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < count) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ (BestIndexForMask rows lens count mask first) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior) ” &&
  “ (AppendRowPrefix rows lens prior first position output) ”
  &&  (((lengths + (first * sizeof(INT)))) # Int |-> ((Znth first lens (0 : Int))))
  ** (intArray.missing_i lengths first (0 : Int) count lens)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full lengths count lens)
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= ((first * number_width) + position)) ” &&
  “ (((first * number_width) + position) < (count * number_width)) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length < (sum (lens))) ” &&
  “ (mask <= INT_MAX) ” &&
  “ (state_count <= INT_MAX) ” &&
  “ (mask >= INT_MIN) ” &&
  “ (state_count >= INT_MIN) ” &&
  “ (position < (Znth first lens (0 : Int))) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices)) = state_count) ” &&
  “ (first = ((@Znth Int) (mask) (choices) ((0 : Int)))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < count) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ (BestIndexForMask rows lens count mask first) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior) ” &&
  “ (AppendRowPrefix rows lens prior first position output) ”
  &&  (((numbers + (((first * number_width) + position) * sizeof(INT)))) # Int |-> ((Znth ((first * number_width) + position) flat (0 : Int))))
  ** (intArray.missing_i numbers ((first * number_width) + position) (0 : Int) (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))

noncomputable def concatenating_numbers_dp_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (choices : (List Int)) (prior : (List Int)) (output : (List Int)) (state_count : Int) (mask : Int) (first : Int) (position : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= ((first * number_width) + position))) (PreH2 : (((first * number_width) + position) < (count * number_width))) (PreH3 : ((0 : Int) <= result_length)) (PreH4 : (result_length < (sum (lens)))) (PreH5 : (mask <= INT_MAX)) (PreH6 : (state_count <= INT_MAX)) (PreH7 : (mask >= INT_MIN)) (PreH8 : (state_count >= INT_MIN)) (PreH9 : (position < (Znth first lens (0 : Int)))) (PreH10 : (state_count = (Z.shiftl (1) (count)))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (1 <= mask)) (PreH18 : (mask < state_count)) (PreH19 : (((@Zlength Int) (choices)) = state_count)) (PreH20 : (first = ((@Znth Int) (mask) (choices) ((0 : Int))))) (PreH21 : ((0 : Int) <= first)) (PreH22 : (first < count)) (PreH23 : ((0 : Int) <= position)) (PreH24 : (position <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH25 : (1 <= ((@Znth Int) (first) (lens) ((0 : Int))))) (PreH26 : (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width)) (PreH27 : (result_length = ((@Zlength Int) (output)))) (PreH28 : ((0 : Int) <= result_length)) (PreH29 : ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens)))) (PreH30 : (((@Zlength (List Int)) (rows)) = count)) (PreH31 : (((@Zlength Int) (lens)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows)))))))) (PreH39 : (FlatRows flat rows count number_width)) (PreH40 : (DPTablePrefix rows lens count state_count choices)) (PreH41 : (BestIndexForMask rows lens count mask first)) (PreH42 : (GreedyOutputPrefix rows lens count mask prior)) (PreH43 : (AppendRowPrefix rows lens prior first position output)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= ((first * number_width) + position)) ” &&
  “ (((first * number_width) + position) < (count * number_width)) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length < (sum (lens))) ” &&
  “ (mask <= INT_MAX) ” &&
  “ (state_count <= INT_MAX) ” &&
  “ (mask >= INT_MIN) ” &&
  “ (state_count >= INT_MIN) ” &&
  “ (position < (Znth first lens (0 : Int))) ” &&
  “ (state_count = (Z.shiftl (1) (count))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (1 <= mask) ” &&
  “ (mask < state_count) ” &&
  “ (((@Zlength Int) (choices)) = state_count) ” &&
  “ (first = ((@Znth Int) (mask) (choices) ((0 : Int)))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first < count) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (first) (lens) ((0 : Int)))) ” &&
  “ (((@Znth Int) (first) (lens) ((0 : Int))) <= number_width) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ ((result_length + (((@Znth Int) (first) (lens) ((0 : Int))) - position)) <= (sum (lens))) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_indices (rows) (lens) ((all_indices (((@Zlength (List Int)) (rows))))))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (DPTablePrefix rows lens count state_count choices) ” &&
  “ (BestIndexForMask rows lens count mask first) ” &&
  “ (GreedyOutputPrefix rows lens count mask prior) ” &&
  “ (AppendRowPrefix rows lens prior first position output) ”
  &&  (((result + (result_length * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.full ( &( "best_first" ) ) state_count choices)
  ** (intArray.undef_seg ( &( "best_first" ) ) (Z.shiftl (1) (count)) 1048576)
  ** (intArray.seg result (0 : Int) result_length output)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_compare_concatenated_order_safety_wit_2 : compare_concatenated_order_safety_wit_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_3 : compare_concatenated_order_safety_wit_3 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_4 : compare_concatenated_order_safety_wit_4 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_5 : compare_concatenated_order_safety_wit_5 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_6 : compare_concatenated_order_safety_wit_6 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_7 : compare_concatenated_order_safety_wit_7 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_8 : compare_concatenated_order_safety_wit_8 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_9 : compare_concatenated_order_safety_wit_9 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_10 : compare_concatenated_order_safety_wit_10 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_11 : compare_concatenated_order_safety_wit_11 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_12 : compare_concatenated_order_safety_wit_12 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_13 : compare_concatenated_order_safety_wit_13 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_14 : compare_concatenated_order_safety_wit_14 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_15 : compare_concatenated_order_safety_wit_15 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_16 : compare_concatenated_order_safety_wit_16 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_17 : compare_concatenated_order_safety_wit_17 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_18 : compare_concatenated_order_safety_wit_18 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_1 : compare_concatenated_order_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_2 : compare_concatenated_order_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_3 : compare_concatenated_order_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_4 : compare_concatenated_order_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_5 : compare_concatenated_order_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_compare_concatenated_order_partial_solve_wit_6 : compare_concatenated_order_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_2 : concatenating_numbers_dp_safety_wit_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_3 : concatenating_numbers_dp_safety_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_4 : concatenating_numbers_dp_safety_wit_4 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_5 : concatenating_numbers_dp_safety_wit_5 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_6 : concatenating_numbers_dp_safety_wit_6 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_7 : concatenating_numbers_dp_safety_wit_7 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_8 : concatenating_numbers_dp_safety_wit_8 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_9 : concatenating_numbers_dp_safety_wit_9 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_10 : concatenating_numbers_dp_safety_wit_10 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_11 : concatenating_numbers_dp_safety_wit_11 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_13 : concatenating_numbers_dp_safety_wit_13 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_14 : concatenating_numbers_dp_safety_wit_14 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_15 : concatenating_numbers_dp_safety_wit_15 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_16 : concatenating_numbers_dp_safety_wit_16 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_17 : concatenating_numbers_dp_safety_wit_17 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_18 : concatenating_numbers_dp_safety_wit_18 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_19 : concatenating_numbers_dp_safety_wit_19 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_20 : concatenating_numbers_dp_safety_wit_20 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_21 : concatenating_numbers_dp_safety_wit_21 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_22 : concatenating_numbers_dp_safety_wit_22 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_23 : concatenating_numbers_dp_safety_wit_23 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_24 : concatenating_numbers_dp_safety_wit_24 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_25 : concatenating_numbers_dp_safety_wit_25 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_26 : concatenating_numbers_dp_safety_wit_26 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_27 : concatenating_numbers_dp_safety_wit_27 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_28 : concatenating_numbers_dp_safety_wit_28 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_29 : concatenating_numbers_dp_safety_wit_29 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_30 : concatenating_numbers_dp_safety_wit_30 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_31 : concatenating_numbers_dp_safety_wit_31 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_33 : concatenating_numbers_dp_safety_wit_33 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_7 : concatenating_numbers_dp_entail_wit_7 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_return_wit_1 : concatenating_numbers_dp_return_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_1 : concatenating_numbers_dp_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_2 : concatenating_numbers_dp_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_3 : concatenating_numbers_dp_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_4 : concatenating_numbers_dp_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_5 : concatenating_numbers_dp_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_6 : concatenating_numbers_dp_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_7 : concatenating_numbers_dp_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_8 : concatenating_numbers_dp_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_9 : concatenating_numbers_dp_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_partial_solve_wit_10 : concatenating_numbers_dp_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_compare_concatenated_order_safety_wit_1 : compare_concatenated_order_safety_wit_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_1 : compare_concatenated_order_entail_wit_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_2 : compare_concatenated_order_entail_wit_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_3 : compare_concatenated_order_entail_wit_3 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_4_1 : compare_concatenated_order_entail_wit_4_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_4_2 : compare_concatenated_order_entail_wit_4_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_5 : compare_concatenated_order_entail_wit_5 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_6 : compare_concatenated_order_entail_wit_6 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_7_1 : compare_concatenated_order_entail_wit_7_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_7_2 : compare_concatenated_order_entail_wit_7_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_entail_wit_8 : compare_concatenated_order_entail_wit_8 (programVariables := programVariables)
  proof_of_compare_concatenated_order_return_wit_1 : compare_concatenated_order_return_wit_1 (programVariables := programVariables)
  proof_of_compare_concatenated_order_return_wit_2 : compare_concatenated_order_return_wit_2 (programVariables := programVariables)
  proof_of_compare_concatenated_order_return_wit_3 : compare_concatenated_order_return_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_1 : concatenating_numbers_dp_safety_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_12 : concatenating_numbers_dp_safety_wit_12 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_safety_wit_32 : concatenating_numbers_dp_safety_wit_32 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_1 : concatenating_numbers_dp_entail_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_2 : concatenating_numbers_dp_entail_wit_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_3 : concatenating_numbers_dp_entail_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_4 : concatenating_numbers_dp_entail_wit_4 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_5 : concatenating_numbers_dp_entail_wit_5 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_6_1 : concatenating_numbers_dp_entail_wit_6_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_6_2 : concatenating_numbers_dp_entail_wit_6_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_6_3 : concatenating_numbers_dp_entail_wit_6_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_8 : concatenating_numbers_dp_entail_wit_8 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_9 : concatenating_numbers_dp_entail_wit_9 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_10 : concatenating_numbers_dp_entail_wit_10 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_11 : concatenating_numbers_dp_entail_wit_11 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_12 : concatenating_numbers_dp_entail_wit_12 (programVariables := programVariables)
  proof_of_concatenating_numbers_dp_entail_wit_13 : concatenating_numbers_dp_entail_wit_13 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers_dp.concatenating_numbers_dp_goal
