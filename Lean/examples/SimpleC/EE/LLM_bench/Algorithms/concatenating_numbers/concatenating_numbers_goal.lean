import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance concatenating_numbers_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def quicksort_numbers_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= count)) (PreH7 : ((-1) <= high)) (PreH8 : (high < count)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : (((@Zlength (List Int)) (rows)) = count)) (PreH12 : (((@Zlength Int) (lens)) = count)) (PreH13 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH20 : (FlatRows flat rows count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) > low)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= count)) (PreH8 : ((-1) <= high)) (PreH9 : (high < count)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ False ”

noncomputable def quicksort_numbers_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high >= count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ False ”

noncomputable def quicksort_numbers_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  ((( &( "boundary" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "pivot_length" ) )) # Int |-> ((Znth high lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ ((low - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low - 1)) ”

noncomputable def quicksort_numbers_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  ((( &( "boundary" ) )) # Int |->_)
  ** (intArray.full lengths count lens)
  ** ((( &( "pivot_length" ) )) # Int |-> ((Znth high lens (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full numbers (count * number_width) flat)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((Znth scan lens1 (0 : Int)) + pivot_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth scan lens1 (0 : Int)) + pivot_length)) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((Znth scan lens1 (0 : Int)) + pivot_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth scan lens1 (0 : Int)) + pivot_length)) ”
)

noncomputable def quicksort_numbers_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((Znth scan lens1 (0 : Int)) + pivot_length) <= INT_MAX) ”

noncomputable def quicksort_numbers_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "total_length" ) )) # Int |->_)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((INT_MIN) <= ((Znth scan lens1 (0 : Int)) + pivot_length)) ”

noncomputable def quicksort_numbers_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "comparison" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |-> (((Znth scan lens1 (0 : Int)) + pivot_length)))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "position" ) )) # Int |->_)
  ** ((( &( "comparison" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "total_length" ) )) # Int |-> (((Znth scan lens1 (0 : Int)) + pivot_length)))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "left_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((scan * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((scan * number_width) + position)) ”

noncomputable def quicksort_numbers_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "left_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((scan * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (scan * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "left_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((high * number_width) + (position - current_length)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((high * number_width) + (position - current_length))) ”

noncomputable def quicksort_numbers_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "left_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((position - current_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (position - current_length)) ”

noncomputable def quicksort_numbers_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "left_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((high * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (high * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((high * number_width) + position) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((high * number_width) + position)) ”

noncomputable def quicksort_numbers_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((high * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (high * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((scan * number_width) + (position - pivot_length)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((scan * number_width) + (position - pivot_length))) ”

noncomputable def quicksort_numbers_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((position - pivot_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (position - pivot_length)) ”

noncomputable def quicksort_numbers_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "right_digit" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((scan * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (scan * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** ((( &( "right_digit" ) )) # Int |-> (right_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((left_digit - right_digit) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left_digit - right_digit)) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** ((( &( "right_digit" ) )) # Int |-> (right_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((left_digit - right_digit) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left_digit - right_digit)) ”
)

noncomputable def quicksort_numbers_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** ((( &( "right_digit" ) )) # Int |-> (right_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((left_digit - right_digit) <= INT_MAX) ”

noncomputable def quicksort_numbers_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** ((( &( "left_digit" ) )) # Int |-> (left_digit))
  ** ((( &( "right_digit" ) )) # Int |-> (right_digit))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((INT_MIN) <= (left_digit - right_digit)) ”

noncomputable def quicksort_numbers_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit = right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((position + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (position + 1)) ”

noncomputable def quicksort_numbers_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit = right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : ((0 : Int) <= (scan * number_width))) (PreH2 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH3 : ((0 : Int) <= (high * number_width))) (PreH4 : (((high * number_width) + number_width) <= (count * number_width))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : ((0 : Int) <= low)) (PreH10 : (low < high)) (PreH11 : (high < count)) (PreH12 : ((low - 1) <= boundary)) (PreH13 : (boundary < scan)) (PreH14 : (low <= scan)) (PreH15 : (scan < high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH19 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH20 : (1 <= current_length)) (PreH21 : (current_length <= number_width)) (PreH22 : (1 <= pivot_length)) (PreH23 : (pivot_length <= number_width)) (PreH24 : (total_length = (current_length + pivot_length))) (PreH25 : (((@Zlength (List Int)) (rows1)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH34 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH35 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH36 : ((sum (lens1)) = (sum (lens)))) (PreH37 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison > (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "column" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((boundary + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (boundary + 1)) ”

noncomputable def quicksort_numbers_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison > (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "column" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison > (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "column" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "boundary" ) )) # Int |-> ((boundary + 1)))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((( &( "temporary_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((boundary * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((boundary * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((( &( "temporary_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((boundary * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (boundary * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((boundary * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((boundary * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((boundary * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (boundary * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((scan * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((scan * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((scan * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (scan * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (((scan * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((scan * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((scan * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (scan * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((scan * number_width) + column)) ((Znth ((boundary * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((column + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (column + 1)) ”

noncomputable def quicksort_numbers_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((scan * number_width) + column)) ((Znth ((boundary * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full lengths count lens1)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "position" ) )) # Int |->_)
  ** ((( &( "temporary_length" ) )) # Int |->_)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : ((0 : Int) <= (high * number_width))) (PreH2 : (((high * number_width) + number_width) <= (count * number_width))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1))) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((scan + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (scan + 1)) ”

noncomputable def quicksort_numbers_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : ((0 : Int) <= (high * number_width))) (PreH2 : (((high * number_width) + number_width) <= (count * number_width))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1))) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan >= high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ ((boundary + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (boundary + 1)) ”

noncomputable def quicksort_numbers_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan >= high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan >= high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "column" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "pivot" ) )) # Int |-> ((boundary + 1)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_numbers_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((( &( "temporary_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ (((pivot * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((pivot * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((( &( "temporary_digit" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ ((pivot * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ (((pivot * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((pivot * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ ((pivot * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ (((high * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((high * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ ((high * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (high * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ (((high * number_width) + column) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((high * number_width) + column)) ”

noncomputable def quicksort_numbers_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** ((( &( "temporary_digit" ) )) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ ((high * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (high * number_width)) ”

noncomputable def quicksort_numbers_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((high * number_width) + column)) ((Znth ((pivot * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ ((column + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (column + 1)) ”

noncomputable def quicksort_numbers_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((high * number_width) + column)) ((Znth ((pivot * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "column" ) )) # Int |-> (column))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot > low)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((pivot - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot - 1)) ”

noncomputable def quicksort_numbers_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot > low)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((pivot + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot + 1)) ”

noncomputable def quicksort_numbers_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot >= high)) (PreH2 : (pivot <= low)) (PreH3 : ((0 : Int) <= (pivot * number_width))) (PreH4 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PairedPermutation rows rows1 lens lens1)) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ False ”

noncomputable def quicksort_numbers_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : ((0 : Int) <= (pivot * number_width))) (PreH4 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PairedPermutation rows rows1 lens lens1)) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((pivot + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pivot + 1)) ”

noncomputable def quicksort_numbers_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : ((0 : Int) <= (pivot * number_width))) (PreH4 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PairedPermutation rows rows1 lens lens1)) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_numbers_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  (intArray.full lengths count lens)
  ** (intArray.full numbers (count * number_width) flat)
|--
  EX rows1 : (List (List Int)), EX lens1 : (List Int), EX flat1 : (List Int),
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (low <= low) ” &&
  “ (low <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((Znth high lens (0 : Int)) = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= (Znth high lens (0 : Int))) ” &&
  “ ((Znth high lens (0 : Int)) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high (low - 1) low) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  TT && emp 
|--
  “ (PartitionScanState rows rows lens lens low high (low - 1) low) ” &&
  “ ((Znth high lens (0 : Int)) <= number_width) ” &&
  “ (1 <= (Znth high lens (0 : Int))) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  (PartitionScanState rows rows lens lens low high (low - 1) low)

noncomputable def quicksort_numbers_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  ((Znth high lens (0 : Int)) <= number_width)

noncomputable def quicksort_numbers_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  (1 <= (Znth high lens (0 : Int)))

noncomputable def quicksort_numbers_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  (((high * number_width) + number_width) <= (count * number_width))

noncomputable def quicksort_numbers_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ ((Znth scan lens1 (0 : Int)) = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= (Znth scan lens1 (0 : Int))) ” &&
  “ ((Znth scan lens1 (0 : Int)) <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((Znth scan lens1 (0 : Int)) + pivot_length) = ((Znth scan lens1 (0 : Int)) + pivot_length)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth scan lens1 (0 : Int)) + pivot_length)) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high (0 : Int)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (ConcatComparePrefix rows1 lens1 scan high (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth scan lens1 (0 : Int)) + pivot_length)) ” &&
  “ ((Znth scan lens1 (0 : Int)) <= number_width) ” &&
  “ (1 <= (Znth scan lens1 (0 : Int))) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (ConcatComparePrefix rows1 lens1 scan high (0 : Int))

noncomputable def quicksort_numbers_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((0 : Int) <= ((Znth scan lens1 (0 : Int)) + pivot_length))

noncomputable def quicksort_numbers_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((Znth scan lens1 (0 : Int)) <= number_width)

noncomputable def quicksort_numbers_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (1 <= (Znth scan lens1 (0 : Int)))

noncomputable def quicksort_numbers_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (((scan * number_width) + number_width) <= (count * number_width))

noncomputable def quicksort_numbers_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ ((Znth ((scan * number_width) + position) flat1 (0 : Int)) = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ ((Znth ((scan * number_width) + position) flat1 (0 : Int)) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((Znth ((scan * number_width) + position) flat1 (0 : Int)) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))

noncomputable def quicksort_numbers_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ ((Znth ((high * number_width) + (position - current_length)) flat1 (0 : Int)) = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ ((Znth ((high * number_width) + (position - current_length)) flat1 (0 : Int)) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((Znth ((high * number_width) + (position - current_length)) flat1 (0 : Int)) = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))

noncomputable def quicksort_numbers_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_digit = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ ((Znth ((high * number_width) + position) flat1 (0 : Int)) = (ConcatRightDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ ((Znth ((high * number_width) + position) flat1 (0 : Int)) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((Znth ((high * number_width) + position) flat1 (0 : Int)) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))

noncomputable def quicksort_numbers_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_digit = (ConcatLeftDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ ((Znth ((scan * number_width) + (position - pivot_length)) flat1 (0 : Int)) = (ConcatRightDigit (rows1_2) (lens1_2) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high position) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ ((Znth ((scan * number_width) + (position - pivot_length)) flat1 (0 : Int)) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position))) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  ((Znth ((scan * number_width) + (position - pivot_length)) flat1 (0 : Int)) = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))

noncomputable def quicksort_numbers_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit = right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= (position + 1)) ” &&
  “ ((position + 1) <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1_2 lens1_2 scan high (position + 1)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit = right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (ConcatComparePrefix rows1 lens1 scan high (position + 1)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit = right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  (ConcatComparePrefix rows1 lens1 scan high (position + 1))

noncomputable def quicksort_numbers_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (List Int)) (rows1)) = count)) (PreH30 : (((@Zlength Int) (lens1)) = count)) (PreH31 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatCompareOutcome rows1_2 lens1_2 scan high comparison) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "position" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (List Int)) (rows1)) = count)) (PreH30 : (((@Zlength Int) (lens1)) = count)) (PreH31 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (ConcatCompareOutcome rows1 lens1 scan high (0 : Int)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= total_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position <= total_length)) (PreH29 : (((@Zlength (List Int)) (rows1)) = count)) (PreH30 : (((@Zlength Int) (lens1)) = count)) (PreH31 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH38 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH39 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH40 : ((sum (lens1)) = (sum (lens)))) (PreH41 : (FlatRows flat1 rows1 count number_width)) ,
  (ConcatCompareOutcome rows1 lens1 scan high (0 : Int))

noncomputable def quicksort_numbers_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "position" ) )) # Int |-> (position))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary scan) ” &&
  “ (ConcatCompareOutcome rows1_2 lens1_2 scan high (left_digit - right_digit)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "position" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (ConcatCompareOutcome rows1 lens1 scan high (left_digit - right_digit)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) (right_digit : Int) ,
forall (PreH1 : (left_digit ≠ right_digit)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (right_digit = (ConcatRightDigit (rows1) (lens1) (scan) (high) (position)))) (PreH31 : (((@Zlength (List Int)) (rows1)) = count)) (PreH32 : (((@Zlength Int) (lens1)) = count)) (PreH33 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH40 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH41 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH42 : ((sum (lens1)) = (sum (lens)))) (PreH43 : (FlatRows flat1 rows1 count number_width)) ,
  (ConcatCompareOutcome rows1 lens1 scan high (left_digit - right_digit))

noncomputable def quicksort_numbers_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison > (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows_before : (List (List Int)), EX rows_now : (List (List Int)), EX lens1_2 : (List Int), EX flat_now : (List Int),
  “ ((0 : Int) <= ((boundary + 1) * number_width)) ” &&
  “ ((((boundary + 1) * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= (boundary + 1)) ” &&
  “ ((boundary + 1) <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1_2))) ” &&
  “ (PartitionScanState rows rows_before lens lens1_2 low high ((boundary + 1) - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1_2 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now (boundary + 1) scan (0 : Int) number_width) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison > (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  EX rows_now : (List (List Int)),
  “ ((0 : Int) <= ((boundary + 1) * number_width)) ” &&
  “ ((((boundary + 1) * number_width) + number_width) <= (((@Zlength (List Int)) (rows1)) * number_width)) ” &&
  “ (low <= (boundary + 1)) ” &&
  “ ((boundary + 1) <= scan) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= number_width) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high ((boundary + 1) - 1) scan) ” &&
  “ (SwapRowsPrefix rows1 rows_now (boundary + 1) scan (0 : Int) number_width) ” &&
  “ (FlatRows flat1 rows_now ((@Zlength (List Int)) (rows1)) number_width) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((scan * number_width) + column)) ((Znth ((boundary * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** (intArray.full lengths count lens1)
|--
  EX rows_before_2 : (List (List Int)), EX rows_now_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat_now_2 : (List Int),
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= (column + 1)) ” &&
  “ ((column + 1) <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows_before_2 lens lens1_2 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before_2 lens1_2 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before_2 rows_now_2 boundary scan (column + 1) number_width) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat_now_2 rows_now_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat_now_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  TT && emp 
|--
  EX rows_now_2 : (List (List Int)),
  “ ((0 : Int) <= (column + 1)) ” &&
  “ ((column + 1) <= number_width) ” &&
  “ (SwapRowsPrefix rows_before rows_now_2 boundary scan (column + 1) number_width) ” &&
  “ (FlatRows ((@replace_Znth Int) (((scan * number_width) + column)) ((Znth ((boundary * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))) rows_now_2 ((@Zlength (List Int)) (rows_before)) number_width) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  EX rows1 : (List (List Int)), EX lens1_2 : (List Int), EX flat1 : (List Int),
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1 lens lens1_2 low high boundary (scan + 1)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "comparison" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  TT && emp 
|--
  “ (FlatRows flat_now rows_before count number_width) ” &&
  “ ((sum (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))) = (sum (lens))) ” &&
  “ (PartitionScanState rows rows_before lens ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))) low high boundary (scan + 1)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))) = count) ” &&
  “ (pivot_length = ((@Znth Int) (high) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))) ((0 : Int)))) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (FlatRows flat_now rows_before count number_width)

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((sum (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))) = (sum (lens)))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (PartitionScanState rows rows_before lens ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))) low high boundary (scan + 1))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (number_width)) ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (((@Zlength Int) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))))) = count)

noncomputable def quicksort_numbers_entail_wit_9_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (pivot_length = ((@Znth Int) (high) (((@replace_Znth Int) (scan) ((Znth boundary lens1 (0 : Int))) (((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1))))) ((0 : Int))))

noncomputable def quicksort_numbers_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison <= (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "current_length" ) )) # Int |-> (current_length))
  ** ((( &( "total_length" ) )) # Int |-> (total_length))
  ** ((( &( "comparison" ) )) # Int |-> (comparison))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary (scan + 1)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "current_length" ) )) # Int |->_)
  ** ((( &( "total_length" ) )) # Int |->_)
  ** ((( &( "comparison" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison <= (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1)) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) ,
forall (PreH1 : (comparison <= (0 : Int))) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH36 : (ConcatCompareOutcome rows1 lens1 scan high comparison)) (PreH37 : ((sum (lens1)) = (sum (lens)))) (PreH38 : (FlatRows flat1 rows1 count number_width)) ,
  (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1))

noncomputable def quicksort_numbers_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : ((0 : Int) <= (high * number_width))) (PreH2 : (((high * number_width) + number_width) <= (count * number_width))) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low < high)) (PreH9 : (high < count)) (PreH10 : ((low - 1) <= boundary)) (PreH11 : (boundary <= scan)) (PreH12 : (scan < high)) (PreH13 : (1 <= (sum (lens)))) (PreH14 : ((sum (lens)) <= 200)) (PreH15 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH16 : (1 <= pivot_length)) (PreH17 : (pivot_length <= number_width)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PartitionScanState rows rows1 lens lens1 low high boundary (scan + 1))) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < (scan + 1)) ” &&
  “ (low <= (scan + 1)) ” &&
  “ ((scan + 1) <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows1_2 lens lens1_2 low high boundary (scan + 1)) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)

noncomputable def quicksort_numbers_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan >= high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "boundary" ) )) # Int |-> (boundary))
  ** ((( &( "scan" ) )) # Int |-> (scan))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows_before : (List (List Int)), EX rows_now : (List (List Int)), EX lens1_2 : (List Int), EX flat_now : (List Int),
  “ ((0 : Int) <= ((boundary + 1) * number_width)) ” &&
  “ ((((boundary + 1) * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= (boundary + 1)) ” &&
  “ ((boundary + 1) <= high) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1_2))) ” &&
  “ (PartitionScanState rows rows_before lens lens1_2 low high ((boundary + 1) - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now (boundary + 1) high (0 : Int) number_width) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan >= high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  EX rows_now : (List (List Int)),
  “ ((0 : Int) <= ((boundary + 1) * number_width)) ” &&
  “ ((((boundary + 1) * number_width) + number_width) <= (((@Zlength (List Int)) (rows1)) * number_width)) ” &&
  “ (low <= (boundary + 1)) ” &&
  “ ((boundary + 1) <= high) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= number_width) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high ((boundary + 1) - 1) high) ” &&
  “ (SwapRowsPrefix rows1 rows_now (boundary + 1) high (0 : Int) number_width) ” &&
  “ (FlatRows flat1 rows_now ((@Zlength (List Int)) (rows1)) number_width) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((high * number_width) + column)) ((Znth ((pivot * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))))
  ** (intArray.full lengths count lens1)
|--
  EX rows_before_2 : (List (List Int)), EX rows_now_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat_now_2 : (List Int),
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= (column + 1)) ” &&
  “ ((column + 1) <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before_2) (lens1_2))) ” &&
  “ (PartitionScanState rows rows_before_2 lens lens1_2 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before_2 rows_now_2 pivot high (column + 1) number_width) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat_now_2 rows_now_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat_now_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  TT && emp 
|--
  EX rows_now_2 : (List (List Int)),
  “ ((0 : Int) <= (column + 1)) ” &&
  “ ((column + 1) <= number_width) ” &&
  “ (SwapRowsPrefix rows_before rows_now_2 pivot high (column + 1) number_width) ” &&
  “ (FlatRows ((@replace_Znth Int) (((high * number_width) + column)) ((Znth ((pivot * number_width) + column) flat_now (0 : Int))) (((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))) rows_now_2 ((@Zlength (List Int)) (rows_before)) number_width) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))
  ** ((( &( "pivot_length" ) )) # Int |-> (pivot_length))
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  EX rows1 : (List (List Int)), EX lens1_2 : (List Int), EX flat1 : (List Int),
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1_2))) ” &&
  “ (PairedPermutation rows rows1 lens lens1_2) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens1_2 low high) ” &&
  “ (GreedyPartitionedAt rows1 lens1_2 low high pivot) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1_2)
  ** ((( &( "pivot_length" ) )) # Int |->_)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  TT && emp 
|--
  “ (FlatRows flat_now rows_before count number_width) ” &&
  “ ((sum (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))) = (sum (lens))) ” &&
  “ (GreedyPartitionedAt rows_before ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))) low high pivot) ” &&
  “ (SameOutsidePairedRange rows rows_before lens ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))) low high) ” &&
  “ (PairedPermutation rows rows_before lens ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1))))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))) = count) ”
  &&  emp
)

noncomputable def quicksort_numbers_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (FlatRows flat_now rows_before count number_width)

noncomputable def quicksort_numbers_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((sum (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))) = (sum (lens)))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (GreedyPartitionedAt rows_before ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))) low high pivot)

noncomputable def quicksort_numbers_entail_wit_13_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (SameOutsidePairedRange rows rows_before lens ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))) low high)

noncomputable def quicksort_numbers_entail_wit_13_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (PairedPermutation rows rows_before lens ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (number_width)) ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))

noncomputable def quicksort_numbers_entail_wit_13_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (((@Zlength Int) (((@replace_Znth Int) (pivot) (pivot_length) (((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))))) = count)

noncomputable def quicksort_numbers_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) (rows1_2 : (List (List Int))) (lens1_2 : (List Int)) (flat1_2 : (List Int)) ,
forall (PreH1 : (FlatRows flat1_2 rows1_2 count number_width)) (PreH2 : (PairedPermutation rows2 rows1_2 lens2 lens1_2)) (PreH3 : (SameOutsidePairedRange rows2 rows1_2 lens2 lens1_2 (pivot + 1) high)) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1) high)) (PreH5 : (pivot < high)) (PreH6 : (FlatRows flat2 rows2 count number_width)) (PreH7 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH8 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH9 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH10 : (pivot > low)) (PreH11 : ((0 : Int) <= (pivot * number_width))) (PreH12 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH13 : ((0 : Int) <= (high * number_width))) (PreH14 : (((high * number_width) + number_width) <= (count * number_width))) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= low)) (PreH20 : (low < high)) (PreH21 : (high < count)) (PreH22 : (low <= pivot)) (PreH23 : (pivot <= high)) (PreH24 : (1 <= (sum (lens)))) (PreH25 : ((sum (lens)) <= 200)) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PairedPermutation rows rows1 lens lens1)) (PreH36 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH37 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
|--
  EX rows1_3 : (List (List Int)), EX lens1_3 : (List Int), EX flat1_3 : (List Int),
  “ (FlatRows flat1_3 rows1_3 count number_width) ” &&
  “ (PairedPermutation rows rows1_3 lens lens1_3) ” &&
  “ (SameOutsidePairedRange rows rows1_3 lens lens1_3 low high) ” &&
  “ (GreedySortedRange rows1_3 lens1_3 low high) ”
  &&  (intArray.full numbers (count * number_width) flat1_3)
  ** (intArray.full lengths count lens1_3)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) (rows1_2 : (List (List Int))) (lens1_2 : (List Int)) (flat1_2 : (List Int)) ,
forall (PreH1 : (FlatRows flat1_2 rows1_2 count number_width)) (PreH2 : (PairedPermutation rows2 rows1_2 lens2 lens1_2)) (PreH3 : (SameOutsidePairedRange rows2 rows1_2 lens2 lens1_2 (pivot + 1) high)) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1) high)) (PreH5 : (pivot < high)) (PreH6 : (FlatRows flat2 rows2 count number_width)) (PreH7 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH8 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH9 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH10 : (pivot > low)) (PreH11 : ((0 : Int) <= (pivot * number_width))) (PreH12 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH13 : ((0 : Int) <= (high * number_width))) (PreH14 : (((high * number_width) + number_width) <= (count * number_width))) (PreH15 : (1 <= count)) (PreH16 : (count <= 20)) (PreH17 : (1 <= number_width)) (PreH18 : (number_width <= 10)) (PreH19 : ((0 : Int) <= low)) (PreH20 : (low < high)) (PreH21 : (high < count)) (PreH22 : (low <= pivot)) (PreH23 : (pivot <= high)) (PreH24 : (1 <= (sum (lens)))) (PreH25 : ((sum (lens)) <= 200)) (PreH26 : (((@Zlength (List Int)) (rows1)) = count)) (PreH27 : (((@Zlength Int) (lens1)) = count)) (PreH28 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH35 : (PairedPermutation rows rows1 lens lens1)) (PreH36 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH37 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  EX rows1_3 : (List (List Int)),
  “ (FlatRows flat1_2 rows1_3 ((@Zlength (List Int)) (rows1)) number_width) ” &&
  “ (PairedPermutation rows rows1_3 lens lens1_2) ” &&
  “ (SameOutsidePairedRange rows rows1_3 lens lens1_2 low high) ” &&
  “ (GreedySortedRange rows1_3 lens1_2 low high) ”
  &&  emp
)

noncomputable def quicksort_numbers_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot >= high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int),
  “ (FlatRows flat1_2 rows1_2 count number_width) ” &&
  “ (PairedPermutation rows rows1_2 lens lens1_2) ” &&
  “ (SameOutsidePairedRange rows rows1_2 lens lens1_2 low high) ” &&
  “ (GreedySortedRange rows1_2 lens1_2 low high) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot >= high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  EX rows1_2 : (List (List Int)),
  “ (FlatRows flat2 rows1_2 ((@Zlength (List Int)) (rows1)) number_width) ” &&
  “ (PairedPermutation rows rows1_2 lens lens2) ” &&
  “ (SameOutsidePairedRange rows rows1_2 lens lens2 low high) ” &&
  “ (GreedySortedRange rows1_2 lens2 low high) ”
  &&  emp
)

noncomputable def quicksort_numbers_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) (rows1_2 : (List (List Int))) (lens1_2 : (List Int)) (flat1_2 : (List Int)) ,
forall (PreH1 : (FlatRows flat1_2 rows1_2 count number_width)) (PreH2 : (PairedPermutation rows1 rows1_2 lens1 lens1_2)) (PreH3 : (SameOutsidePairedRange rows1 rows1_2 lens1 lens1_2 (pivot + 1) high)) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1) high)) (PreH5 : (pivot < high)) (PreH6 : (pivot <= low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
|--
  EX rows1_3 : (List (List Int)), EX lens1_3 : (List Int), EX flat1_3 : (List Int),
  “ (FlatRows flat1_3 rows1_3 count number_width) ” &&
  “ (PairedPermutation rows rows1_3 lens lens1_3) ” &&
  “ (SameOutsidePairedRange rows rows1_3 lens lens1_3 low high) ” &&
  “ (GreedySortedRange rows1_3 lens1_3 low high) ”
  &&  (intArray.full numbers (count * number_width) flat1_3)
  ** (intArray.full lengths count lens1_3)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) (rows1_2 : (List (List Int))) (lens1_2 : (List Int)) (flat1_2 : (List Int)) ,
forall (PreH1 : (FlatRows flat1_2 rows1_2 count number_width)) (PreH2 : (PairedPermutation rows1 rows1_2 lens1 lens1_2)) (PreH3 : (SameOutsidePairedRange rows1 rows1_2 lens1 lens1_2 (pivot + 1) high)) (PreH4 : (GreedySortedRange rows1_2 lens1_2 (pivot + 1) high)) (PreH5 : (pivot < high)) (PreH6 : (pivot <= low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  EX rows1_3 : (List (List Int)),
  “ (FlatRows flat1_2 rows1_3 ((@Zlength (List Int)) (rows1)) number_width) ” &&
  “ (PairedPermutation rows rows1_3 lens lens1_2) ” &&
  “ (SameOutsidePairedRange rows rows1_3 lens lens1_2 low high) ” &&
  “ (GreedySortedRange rows1_3 lens1_2 low high) ”
  &&  emp
)

noncomputable def quicksort_numbers_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= count)) (PreH9 : ((-1) <= high)) (PreH10 : (high < count)) (PreH11 : (1 <= (sum (lens)))) (PreH12 : ((sum (lens)) <= 200)) (PreH13 : (((@Zlength (List Int)) (rows)) = count)) (PreH14 : (((@Zlength Int) (lens)) = count)) (PreH15 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH22 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  EX rows1 : (List (List Int)), EX lens1 : (List Int), EX flat1 : (List Int),
  “ (FlatRows flat1 rows1 count number_width) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens1 low high) ” &&
  “ (GreedySortedRange rows1 lens1 low high) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low >= high)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (1 <= count)) (PreH4 : (count <= 20)) (PreH5 : (1 <= number_width)) (PreH6 : (number_width <= 10)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= count)) (PreH9 : ((-1) <= high)) (PreH10 : (high < count)) (PreH11 : (1 <= (sum (lens)))) (PreH12 : ((sum (lens)) <= 200)) (PreH13 : (((@Zlength (List Int)) (rows)) = count)) (PreH14 : (((@Zlength Int) (lens)) = count)) (PreH15 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH22 : (FlatRows flat rows count number_width)) ,
  TT && emp 
|--
  EX rows1 : (List (List Int)),
  “ (FlatRows flat rows1 ((@Zlength (List Int)) (rows)) number_width) ” &&
  “ (PairedPermutation rows rows1 lens lens) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens low high) ” &&
  “ (GreedySortedRange rows1 lens low high) ”
  &&  emp
)

noncomputable def quicksort_numbers_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) ,
forall (PreH1 : (high < count)) (PreH2 : (low < high)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= count)) (PreH10 : ((-1) <= high)) (PreH11 : (high < count)) (PreH12 : (1 <= (sum (lens)))) (PreH13 : ((sum (lens)) <= 200)) (PreH14 : (((@Zlength (List Int)) (rows)) = count)) (PreH15 : (((@Zlength Int) (lens)) = count)) (PreH16 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH23 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
|--
  “ (high < count) ” &&
  “ (low < high) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= count) ” &&
  “ ((-1) <= high) ” &&
  “ (high < count) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens))) ” &&
  “ (FlatRows flat rows count number_width) ”
  &&  (((lengths + (high * sizeof(INT)))) # Int |-> ((Znth high lens (0 : Int))))
  ** (intArray.missing_i lengths high (0 : Int) count lens)
  ** (intArray.full numbers (count * number_width) flat)

noncomputable def quicksort_numbers_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (boundary : Int) (scan : Int) (pivot_length : Int) ,
forall (PreH1 : (scan < high)) (PreH2 : ((0 : Int) <= (high * number_width))) (PreH3 : (((high * number_width) + number_width) <= (count * number_width))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low < high)) (PreH10 : (high < count)) (PreH11 : ((low - 1) <= boundary)) (PreH12 : (boundary < scan)) (PreH13 : (low <= scan)) (PreH14 : (scan <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH18 : (1 <= pivot_length)) (PreH19 : (pivot_length <= number_width)) (PreH20 : (((@Zlength (List Int)) (rows1)) = count)) (PreH21 : (((@Zlength Int) (lens1)) = count)) (PreH22 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH29 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (scan < high) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** (intArray.missing_i lengths scan (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat1)

noncomputable def quicksort_numbers_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position < current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (position < current_length) ” &&
  “ (position < total_length) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1 lens1 scan high position) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((numbers + (((scan * number_width) + position) * sizeof(INT)))) # Int |-> ((Znth ((scan * number_width) + position) flat1 (0 : Int))))
  ** (intArray.missing_i numbers ((scan * number_width) + position) (0 : Int) (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) ,
forall (PreH1 : (position >= current_length)) (PreH2 : (position < total_length)) (PreH3 : ((0 : Int) <= (scan * number_width))) (PreH4 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : ((low - 1) <= boundary)) (PreH15 : (boundary < scan)) (PreH16 : (low <= scan)) (PreH17 : (scan < high)) (PreH18 : (1 <= (sum (lens)))) (PreH19 : ((sum (lens)) <= 200)) (PreH20 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH21 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH22 : (1 <= current_length)) (PreH23 : (current_length <= number_width)) (PreH24 : (1 <= pivot_length)) (PreH25 : (pivot_length <= number_width)) (PreH26 : (total_length = (current_length + pivot_length))) (PreH27 : (comparison = (0 : Int))) (PreH28 : ((0 : Int) <= position)) (PreH29 : (position <= total_length)) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (position >= current_length) ” &&
  “ (position < total_length) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position <= total_length) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1 lens1 scan high position) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((numbers + (((high * number_width) + (position - current_length)) * sizeof(INT)))) # Int |-> ((Znth ((high * number_width) + (position - current_length)) flat1 (0 : Int))))
  ** (intArray.missing_i numbers ((high * number_width) + (position - current_length)) (0 : Int) (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position < pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (position < pivot_length) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1 lens1 scan high position) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((numbers + (((high * number_width) + position) * sizeof(INT)))) # Int |-> ((Znth ((high * number_width) + position) flat1 (0 : Int))))
  ** (intArray.missing_i numbers ((high * number_width) + position) (0 : Int) (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (scan : Int) (boundary : Int) (pivot_length : Int) (current_length : Int) (total_length : Int) (comparison : Int) (position : Int) (left_digit : Int) ,
forall (PreH1 : (position >= pivot_length)) (PreH2 : ((0 : Int) <= (scan * number_width))) (PreH3 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : ((low - 1) <= boundary)) (PreH14 : (boundary < scan)) (PreH15 : (low <= scan)) (PreH16 : (scan < high)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int))))) (PreH21 : (1 <= current_length)) (PreH22 : (current_length <= number_width)) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (total_length = (current_length + pivot_length))) (PreH26 : (comparison = (0 : Int))) (PreH27 : ((0 : Int) <= position)) (PreH28 : (position < total_length)) (PreH29 : (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position)))) (PreH30 : (((@Zlength (List Int)) (rows1)) = count)) (PreH31 : (((@Zlength Int) (lens1)) = count)) (PreH32 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH39 : (PartitionScanState rows rows1 lens lens1 low high boundary scan)) (PreH40 : (ConcatComparePrefix rows1 lens1 scan high position)) (PreH41 : ((sum (lens1)) = (sum (lens)))) (PreH42 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (position >= pivot_length) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ ((low - 1) <= boundary) ” &&
  “ (boundary < scan) ” &&
  “ (low <= scan) ” &&
  “ (scan < high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (current_length = ((@Znth Int) (scan) (lens1) ((0 : Int)))) ” &&
  “ (1 <= current_length) ” &&
  “ (current_length <= number_width) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (total_length = (current_length + pivot_length)) ” &&
  “ (comparison = (0 : Int)) ” &&
  “ ((0 : Int) <= position) ” &&
  “ (position < total_length) ” &&
  “ (left_digit = (ConcatLeftDigit (rows1) (lens1) (scan) (high) (position))) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PartitionScanState rows rows1 lens lens1 low high boundary scan) ” &&
  “ (ConcatComparePrefix rows1 lens1 scan high position) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((numbers + (((scan * number_width) + (position - pivot_length)) * sizeof(INT)))) # Int |-> ((Znth ((scan * number_width) + (position - pivot_length)) flat1 (0 : Int))))
  ** (intArray.missing_i numbers ((scan * number_width) + (position - pivot_length)) (0 : Int) (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((boundary * number_width) + column) * sizeof(INT)))) # Int |-> ((Znth ((boundary * number_width) + column) flat_now (0 : Int))))
  ** (intArray.missing_i numbers ((boundary * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((scan * number_width) + column) * sizeof(INT)))) # Int |-> ((Znth ((scan * number_width) + column) flat_now (0 : Int))))
  ** (intArray.missing_i numbers ((scan * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((boundary * number_width) + column) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i numbers ((boundary * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((scan * number_width) + column) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i numbers ((scan * number_width) + column) (0 : Int) (count * number_width) ((@replace_Znth Int) (((boundary * number_width) + column)) ((Znth ((scan * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (boundary * sizeof(INT)))) # Int |-> ((Znth boundary lens1 (0 : Int))))
  ** (intArray.missing_i lengths boundary (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int |-> ((Znth scan lens1 (0 : Int))))
  ** (intArray.missing_i lengths scan (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (boundary * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lengths boundary (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (boundary : Int) (scan : Int) (column : Int) (pivot_length : Int) (comparison : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (boundary * number_width))) (PreH3 : (((boundary * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (scan * number_width))) (PreH5 : (((scan * number_width) + number_width) <= (count * number_width))) (PreH6 : ((0 : Int) <= (high * number_width))) (PreH7 : (((high * number_width) + number_width) <= (count * number_width))) (PreH8 : (1 <= count)) (PreH9 : (count <= 20)) (PreH10 : (1 <= number_width)) (PreH11 : (number_width <= 10)) (PreH12 : ((0 : Int) <= low)) (PreH13 : (low < high)) (PreH14 : (high < count)) (PreH15 : (low <= boundary)) (PreH16 : (boundary <= scan)) (PreH17 : (scan < high)) (PreH18 : ((0 : Int) <= column)) (PreH19 : (column <= number_width)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH23 : (1 <= pivot_length)) (PreH24 : (pivot_length <= number_width)) (PreH25 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH26 : (((@Zlength Int) (lens1)) = count)) (PreH27 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH30 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH31 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH34 : (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan)) (PreH35 : (ConcatCompareOutcome rows_before lens1 scan high comparison)) (PreH36 : (comparison > (0 : Int))) (PreH37 : (SwapRowsPrefix rows_before rows_now boundary scan column number_width)) (PreH38 : ((sum (lens1)) = (sum (lens)))) (PreH39 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count ((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (boundary * number_width)) ” &&
  “ (((boundary * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (scan * number_width)) ” &&
  “ (((scan * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= boundary) ” &&
  “ (boundary <= scan) ” &&
  “ (scan < high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (boundary - 1) scan) ” &&
  “ (ConcatCompareOutcome rows_before lens1 scan high comparison) ” &&
  “ (comparison > (0 : Int)) ” &&
  “ (SwapRowsPrefix rows_before rows_now boundary scan column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (scan * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lengths scan (0 : Int) count ((@replace_Znth Int) (boundary) ((Znth scan lens1 (0 : Int))) (lens1)))
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((pivot * number_width) + column) * sizeof(INT)))) # Int |-> ((Znth ((pivot * number_width) + column) flat_now (0 : Int))))
  ** (intArray.missing_i numbers ((pivot * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((high * number_width) + column) * sizeof(INT)))) # Int |-> ((Znth ((high * number_width) + column) flat_now (0 : Int))))
  ** (intArray.missing_i numbers ((high * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((pivot * number_width) + column) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i numbers ((pivot * number_width) + column) (0 : Int) (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column < number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) ((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** (intArray.full lengths count lens1)
|--
  “ (column < number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((numbers + (((high * number_width) + column) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i numbers ((high * number_width) + column) (0 : Int) (count * number_width) ((@replace_Znth Int) (((pivot * number_width) + column)) ((Znth ((high * number_width) + column) flat_now (0 : Int))) (flat_now)))
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full numbers (count * number_width) flat_now)
  ** (intArray.full lengths count lens1)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (pivot * sizeof(INT)))) # Int |-> ((Znth pivot lens1 (0 : Int))))
  ** (intArray.missing_i lengths pivot (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (high * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lengths high (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows_before : (List (List Int))) (rows_now : (List (List Int))) (lens1 : (List Int)) (flat_now : (List Int)) (pivot : Int) (column : Int) (pivot_length : Int) ,
forall (PreH1 : (column >= number_width)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : ((0 : Int) <= column)) (PreH16 : (column <= number_width)) (PreH17 : (1 <= (sum (lens)))) (PreH18 : ((sum (lens)) <= 200)) (PreH19 : (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int))))) (PreH20 : (1 <= pivot_length)) (PreH21 : (pivot_length <= number_width)) (PreH22 : (((@Zlength (List Int)) (rows_before)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1)))) (PreH31 : (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high)) (PreH32 : (SwapRowsPrefix rows_before rows_now pivot high column number_width)) (PreH33 : ((sum (lens1)) = (sum (lens)))) (PreH34 : (FlatRows flat_now rows_now count number_width)) ,
  (intArray.full lengths count ((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))
  ** (intArray.full numbers (count * number_width) flat_now)
|--
  “ (column >= number_width) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ ((0 : Int) <= column) ” &&
  “ (column <= number_width) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (pivot_length = ((@Znth Int) (high) (lens1) ((0 : Int)))) ” &&
  “ (1 <= pivot_length) ” &&
  “ (pivot_length <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows_before)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows_before))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows_before) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows_before) (lens1))) ” &&
  “ (PartitionScanState rows rows_before lens lens1 low high (pivot - 1) high) ” &&
  “ (SwapRowsPrefix rows_before rows_now pivot high column number_width) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat_now rows_now count number_width) ”
  &&  (((lengths + (pivot * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i lengths pivot (0 : Int) count ((@replace_Znth Int) (high) ((Znth pivot lens1 (0 : Int))) (lens1)))
  ** (intArray.full numbers (count * number_width) flat_now)

noncomputable def quicksort_numbers_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot > low)) (PreH2 : ((0 : Int) <= (pivot * number_width))) (PreH3 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH4 : ((0 : Int) <= (high * number_width))) (PreH5 : (((high * number_width) + number_width) <= (count * number_width))) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : ((0 : Int) <= low)) (PreH11 : (low < high)) (PreH12 : (high < count)) (PreH13 : (low <= pivot)) (PreH14 : (pivot <= high)) (PreH15 : (1 <= (sum (lens)))) (PreH16 : ((sum (lens)) <= 200)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH28 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH29 : ((sum (lens1)) = (sum (lens)))) (PreH30 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= count) ” &&
  “ ((-1) <= (pivot - 1)) ” &&
  “ ((pivot - 1) < count) ” &&
  “ (1 <= (sum (lens1))) ” &&
  “ ((sum (lens1)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ” &&
  “ (pivot > low) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens1 low high) ” &&
  “ (GreedyPartitionedAt rows1 lens1 low high pivot) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def quicksort_numbers_partial_solve_wit_23_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows2) (lens2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows2) (lens2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens2) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows2))) ” &&
  “ (((@Zlength Int) (lens2)) = count) ” &&
  “ (((@Zlength (List Int)) (rows2)) = count) ” &&
  “ ((sum (lens2)) <= 200) ” &&
  “ (1 <= (sum (lens2))) ”
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (1 <= (sum (lens2))) ” &&
  “ ((sum (lens2)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows2)) = count) ” &&
  “ (((@Zlength Int) (lens2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows2) (lens2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows2) (lens2))) ”
)

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (1 <= (sum (lens2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((sum (lens2)) <= 200) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (((@Zlength (List Int)) (rows2)) = count) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ (((@Zlength Int) (lens2)) = count) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens2) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens2) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows2) (lens2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_pure_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot <= INT_MAX)) (PreH2 : (high <= INT_MAX)) (PreH3 : (low <= INT_MAX)) (PreH4 : (number_width <= INT_MAX)) (PreH5 : (count <= INT_MAX)) (PreH6 : (pivot >= INT_MIN)) (PreH7 : (high >= INT_MIN)) (PreH8 : (low >= INT_MIN)) (PreH9 : (number_width >= INT_MIN)) (PreH10 : (count >= INT_MIN)) (PreH11 : (pivot < high)) (PreH12 : (FlatRows flat2 rows2 count number_width)) (PreH13 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH14 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH15 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH16 : (pivot > low)) (PreH17 : ((0 : Int) <= (pivot * number_width))) (PreH18 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH19 : ((0 : Int) <= (high * number_width))) (PreH20 : (((high * number_width) + number_width) <= (count * number_width))) (PreH21 : (1 <= count)) (PreH22 : (count <= 20)) (PreH23 : (1 <= number_width)) (PreH24 : (number_width <= 10)) (PreH25 : ((0 : Int) <= low)) (PreH26 : (low < high)) (PreH27 : (high < count)) (PreH28 : (low <= pivot)) (PreH29 : (pivot <= high)) (PreH30 : (1 <= (sum (lens)))) (PreH31 : ((sum (lens)) <= 200)) (PreH32 : (((@Zlength (List Int)) (rows1)) = count)) (PreH33 : (((@Zlength Int) (lens1)) = count)) (PreH34 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH41 : (PairedPermutation rows rows1 lens lens1)) (PreH42 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH43 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH44 : ((sum (lens1)) = (sum (lens)))) (PreH45 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "scan" ) )) # Int |->_)
  ** ((( &( "boundary" ) )) # Int |->_)
  ** ((( &( "pivot_length" ) )) # Int |->_)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows2) (lens2))) ”

noncomputable def quicksort_numbers_partial_solve_wit_23_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (rows2 : (List (List Int))) (lens2 : (List Int)) (flat2 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (FlatRows flat2 rows2 count number_width)) (PreH3 : (PairedPermutation rows1 rows2 lens1 lens2)) (PreH4 : (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1))) (PreH5 : (GreedySortedRange rows2 lens2 low (pivot - 1))) (PreH6 : (pivot > low)) (PreH7 : ((0 : Int) <= (pivot * number_width))) (PreH8 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH9 : ((0 : Int) <= (high * number_width))) (PreH10 : (((high * number_width) + number_width) <= (count * number_width))) (PreH11 : (1 <= count)) (PreH12 : (count <= 20)) (PreH13 : (1 <= number_width)) (PreH14 : (number_width <= 10)) (PreH15 : ((0 : Int) <= low)) (PreH16 : (low < high)) (PreH17 : (high < count)) (PreH18 : (low <= pivot)) (PreH19 : (pivot <= high)) (PreH20 : (1 <= (sum (lens)))) (PreH21 : ((sum (lens)) <= 200)) (PreH22 : (((@Zlength (List Int)) (rows1)) = count)) (PreH23 : (((@Zlength Int) (lens1)) = count)) (PreH24 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH31 : (PairedPermutation rows rows1 lens lens1)) (PreH32 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH33 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH34 : ((sum (lens1)) = (sum (lens)))) (PreH35 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= (pivot + 1)) ” &&
  “ ((pivot + 1) <= count) ” &&
  “ ((-1) <= high) ” &&
  “ (high < count) ” &&
  “ (1 <= (sum (lens2))) ” &&
  “ ((sum (lens2)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows2)) = count) ” &&
  “ (((@Zlength Int) (lens2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows2) (lens2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows2) (lens2))) ” &&
  “ (FlatRows flat2 rows2 count number_width) ” &&
  “ (pivot < high) ” &&
  “ (FlatRows flat2 rows2 count number_width) ” &&
  “ (PairedPermutation rows1 rows2 lens1 lens2) ” &&
  “ (SameOutsidePairedRange rows1 rows2 lens1 lens2 low (pivot - 1)) ” &&
  “ (GreedySortedRange rows2 lens2 low (pivot - 1)) ” &&
  “ (pivot > low) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens1 low high) ” &&
  “ (GreedyPartitionedAt rows1 lens1 low high pivot) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat2)
  ** (intArray.full lengths count lens2)

noncomputable def quicksort_numbers_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  quicksort_numbers_partial_solve_wit_23_pure (programVariables := programVariables) -> quicksort_numbers_partial_solve_wit_23_aux (programVariables := programVariables)

noncomputable def quicksort_numbers_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (lengths : Int) (count : Int) (number_width : Int) (low : Int) (high : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (pivot : Int) ,
forall (PreH1 : (pivot < high)) (PreH2 : (pivot <= low)) (PreH3 : ((0 : Int) <= (pivot * number_width))) (PreH4 : (((pivot * number_width) + number_width) <= (count * number_width))) (PreH5 : ((0 : Int) <= (high * number_width))) (PreH6 : (((high * number_width) + number_width) <= (count * number_width))) (PreH7 : (1 <= count)) (PreH8 : (count <= 20)) (PreH9 : (1 <= number_width)) (PreH10 : (number_width <= 10)) (PreH11 : ((0 : Int) <= low)) (PreH12 : (low < high)) (PreH13 : (high < count)) (PreH14 : (low <= pivot)) (PreH15 : (pivot <= high)) (PreH16 : (1 <= (sum (lens)))) (PreH17 : ((sum (lens)) <= 200)) (PreH18 : (((@Zlength (List Int)) (rows1)) = count)) (PreH19 : (((@Zlength Int) (lens1)) = count)) (PreH20 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH27 : (PairedPermutation rows rows1 lens lens1)) (PreH28 : (SameOutsidePairedRange rows rows1 lens lens1 low high)) (PreH29 : (GreedyPartitionedAt rows1 lens1 low high pivot)) (PreH30 : ((sum (lens1)) = (sum (lens)))) (PreH31 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= (pivot + 1)) ” &&
  “ ((pivot + 1) <= count) ” &&
  “ ((-1) <= high) ” &&
  “ (high < count) ” &&
  “ (1 <= (sum (lens1))) ” &&
  “ ((sum (lens1)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ” &&
  “ (pivot < high) ” &&
  “ (pivot <= low) ” &&
  “ ((0 : Int) <= (pivot * number_width)) ” &&
  “ (((pivot * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((0 : Int) <= (high * number_width)) ” &&
  “ (((high * number_width) + number_width) <= (count * number_width)) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low < high) ” &&
  “ (high < count) ” &&
  “ (low <= pivot) ” &&
  “ (pivot <= high) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (SameOutsidePairedRange rows rows1 lens lens1 low high) ” &&
  “ (GreedyPartitionedAt rows1 lens1 low high pivot) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)

noncomputable def concatenating_numbers_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (FlatRows flat rows count number_width)) ,
  ((( &( "result_length" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (FlatRows flat rows count number_width)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((count - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (count - 1)) ”

noncomputable def concatenating_numbers_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "result_length" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def concatenating_numbers_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (((i * number_width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * number_width) + j)) ”

noncomputable def concatenating_numbers_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((i * number_width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * number_width)) ”

noncomputable def concatenating_numbers_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
|--
  “ ((result_length + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (result_length + 1)) ”

noncomputable def concatenating_numbers_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> ((result_length + 1)))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def concatenating_numbers_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "result_length" ) )) # Int |-> ((result_length + 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def concatenating_numbers_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** ((( &( "numbers" ) )) # Ptr |-> (numbers))
  ** ((( &( "lengths" ) )) # Ptr |-> (lengths))
  ** ((( &( "result" ) )) # Ptr |-> (result))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "number_width" ) )) # Int |-> (number_width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "result_length" ) )) # Int |-> (result_length))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def concatenating_numbers_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (flat = ((@List.flatten Int) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (intArray2.full numbers count number_width rows)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens))) ” &&
  “ (FlatRows flat rows count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (flat = ((@List.flatten Int) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (intArray2.full numbers count number_width rows)
|--
  “ (FlatRows flat rows count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat)
)

noncomputable def concatenating_numbers_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (flat = ((@List.flatten Int) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (intArray2.full numbers count number_width rows)
|--
  “ (FlatRows flat rows count number_width) ”

noncomputable def concatenating_numbers_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) ,
forall (PreH1 : (1 <= count)) (PreH2 : (count <= 20)) (PreH3 : (1 <= number_width)) (PreH4 : (number_width <= 10)) (PreH5 : (1 <= (sum (lens)))) (PreH6 : ((sum (lens)) <= 200)) (PreH7 : (((@Zlength (List Int)) (rows)) = count)) (PreH8 : (((@Zlength Int) (lens)) = count)) (PreH9 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH16 : (flat = ((@List.flatten Int) (rows)))) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) (DecimalRowValues (rows) (lens)))) ,
  (intArray2.full numbers count number_width rows)
|--
  (intArray.full numbers (count * number_width) flat)

noncomputable def concatenating_numbers_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int), EX output : (List Int),
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PairedPermutation rows rows1_2 lens lens1_2) ” &&
  “ (GreedySorted rows1_2 lens1_2) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (output = (ConcatenatedPrefix (rows1_2) (lens1_2) ((0 : Int)))) ” &&
  “ ((0 : Int) = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** (intArray.seg result (0 : Int) (0 : Int) output)
  ** (intArray.undef_seg result (0 : Int) (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  TT && emp 
|--
  “ (FlatRows flat1 rows count number_width) ” &&
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ” &&
  “ ((@List.nil Int) = (ConcatenatedPrefix (rows) (lens1) ((0 : Int)))) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (GreedySorted rows lens1) ” &&
  “ (PairedPermutation rows rows lens lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ (((@Zlength Int) (lens1)) = count) ”
  &&  emp
)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (FlatRows flat1 rows count number_width)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((@List.nil Int) = (ConcatenatedPrefix (rows) (lens1) ((0 : Int))))

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((sum (lens1)) = (sum (lens)))

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (GreedySorted rows lens1)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (PairedPermutation rows rows lens lens1)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens1)))

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens1)))

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)

noncomputable def concatenating_numbers_entail_wit_2_1_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) ,
forall (PreH1 : (FlatRows flat1 rows1 count number_width)) (PreH2 : (PairedPermutation rows rows1 lens lens1)) (PreH3 : (SameOutsidePairedRange rows rows1 lens lens1 (0 : Int) (count - 1))) (PreH4 : (GreedySortedRange rows1 lens1 (0 : Int) (count - 1))) (PreH5 : (count > 1)) (PreH6 : (1 <= count)) (PreH7 : (count <= 20)) (PreH8 : (1 <= number_width)) (PreH9 : (number_width <= 10)) (PreH10 : (1 <= (sum (lens)))) (PreH11 : ((sum (lens)) <= 200)) (PreH12 : (((@Zlength (List Int)) (rows)) = count)) (PreH13 : (((@Zlength Int) (lens)) = count)) (PreH14 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH21 : (FlatRows flat rows count number_width)) ,
  (((@Zlength Int) (lens1)) = count)

noncomputable def concatenating_numbers_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  EX rows1 : (List (List Int)), EX lens1 : (List Int), EX flat1 : (List Int), EX output : (List Int),
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (GreedySorted rows1 lens1) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (output = (ConcatenatedPrefix (rows1) (lens1) ((0 : Int)))) ” &&
  “ ((0 : Int) = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) (0 : Int) output)
  ** (intArray.undef_seg result (0 : Int) (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  TT && emp 
|--
  “ ((0 : Int) = ((@Zlength Int) ((@List.nil Int)))) ” &&
  “ ((@List.nil Int) = (ConcatenatedPrefix (rows) (lens) ((0 : Int)))) ” &&
  “ (GreedySorted rows lens) ” &&
  “ (PairedPermutation rows rows lens lens) ”
  &&  emp
)

noncomputable def concatenating_numbers_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((0 : Int) = ((@Zlength Int) ((@List.nil Int))))

noncomputable def concatenating_numbers_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  ((@List.nil Int) = (ConcatenatedPrefix (rows) (lens) ((0 : Int))))

noncomputable def concatenating_numbers_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  (GreedySorted rows lens)

noncomputable def concatenating_numbers_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (count : Int) (number_width : Int) ,
forall (PreH1 : (count <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  (PairedPermutation rows rows lens lens)

noncomputable def concatenating_numbers_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int), EX output_2 : (List Int),
  “ ((0 : Int) <= (i * number_width)) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ (((0 : Int) < ((@Znth Int) (i) (lens1_2) ((0 : Int)))) -> (result_length < (sum (lens)))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (lens1_2) ((0 : Int))) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PairedPermutation rows rows1_2 lens lens1_2) ” &&
  “ (GreedySorted rows1_2 lens1_2) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (output_2 = (ConcatenatedOutputPrefix (rows1_2) (lens1_2) (i) ((0 : Int)))) ” &&
  “ (result_length = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** (intArray.seg result (0 : Int) result_length output_2)
  ** (intArray.undef_seg result result_length (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (result_length = ((@Zlength Int) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((0 : Int)))))) ” &&
  “ (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (((0 : Int) < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens)))) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((0 : Int)))) ”
  &&  emp
)

noncomputable def concatenating_numbers_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (result_length = ((@Zlength Int) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((0 : Int))))))

noncomputable def concatenating_numbers_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)

noncomputable def concatenating_numbers_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))

noncomputable def concatenating_numbers_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  ((0 : Int) <= ((@Znth Int) (i) (lens1) ((0 : Int))))

noncomputable def concatenating_numbers_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (((0 : Int) < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))

noncomputable def concatenating_numbers_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (((i * number_width) + number_width) <= (count * number_width))

noncomputable def concatenating_numbers_entail_wit_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((0 : Int))))

noncomputable def concatenating_numbers_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.seg result (0 : Int) (result_length + 1) (output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int), EX output_2 : (List Int),
  “ ((0 : Int) <= (i * number_width)) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ (((j + 1) < ((@Znth Int) (i) (lens1_2) ((0 : Int)))) -> ((result_length + 1) < (sum (lens)))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Znth Int) (i) (lens1_2) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (lens1_2) ((0 : Int))) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PairedPermutation rows rows1_2 lens lens1_2) ” &&
  “ (GreedySorted rows1_2 lens1_2) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (output_2 = (ConcatenatedOutputPrefix (rows1_2) (lens1_2) (i) ((j + 1)))) ” &&
  “ ((result_length + 1) = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= (result_length + 1)) ” &&
  “ ((result_length + 1) <= (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** (intArray.seg result (0 : Int) (result_length + 1) output_2)
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ ((result_length + 1) = ((@Zlength Int) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1)))))) ” &&
  “ (((j + 1) < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> ((result_length + 1) < (sum (lens)))) ” &&
  “ ((output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))) = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1)))) ”
  &&  emp
)

noncomputable def concatenating_numbers_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  ((result_length + 1) = ((@Zlength Int) ((ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1))))))

noncomputable def concatenating_numbers_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (((j + 1) < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> ((result_length + 1) < (sum (lens))))

noncomputable def concatenating_numbers_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  ((output ++ ((Znth ((i * number_width) + j) flat1 (0 : Int)) :: (@List.nil Int))) = (ConcatenatedOutputPrefix (rows1) (lens1) (i) ((j + 1))))

noncomputable def concatenating_numbers_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX rows1_2 : (List (List Int)), EX lens1_2 : (List Int), EX flat1_2 : (List Int), EX output_2 : (List Int),
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (((@Zlength (List Int)) (rows1_2)) = count) ” &&
  “ (((@Zlength Int) (lens1_2)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1_2) (lens1_2))) ” &&
  “ (PairedPermutation rows rows1_2 lens lens1_2) ” &&
  “ (GreedySorted rows1_2 lens1_2) ” &&
  “ ((sum (lens1_2)) = (sum (lens))) ” &&
  “ (output_2 = (ConcatenatedPrefix (rows1_2) (lens1_2) ((i + 1)))) ” &&
  “ (result_length = ((@Zlength Int) (output_2))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (FlatRows flat1_2 rows1_2 count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat1_2)
  ** (intArray.full lengths count lens1_2)
  ** (intArray.seg result (0 : Int) result_length output_2)
  ** (intArray.undef_seg result result_length (sum (lens)))
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  TT && emp 
|--
  “ (result_length = ((@Zlength Int) ((ConcatenatedPrefix (rows1) (lens1) ((i + 1)))))) ” &&
  “ (output = (ConcatenatedPrefix (rows1) (lens1) ((i + 1)))) ”
  &&  emp
)

noncomputable def concatenating_numbers_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (result_length = ((@Zlength Int) ((ConcatenatedPrefix (rows1) (lens1) ((i + 1))))))

noncomputable def concatenating_numbers_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (count : Int) (number_width : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j >= (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (output = (ConcatenatedPrefix (rows1) (lens1) ((i + 1))))

noncomputable def concatenating_numbers_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX lens1_2 : (List Int), EX rows1_2 : (List (List Int)), EX output_2 : (List Int),
  “ (result = result) ” &&
  “ (LargestConcatenation rows lens output_2) ”
  &&  (intArray2.full numbers count number_width rows1_2)
  ** (intArray.full lengths count lens1_2)
  ** (intArray.full result (sum (lens)) output_2)
) ∨
(
forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (result_length : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= count)) (PreH10 : (((@Zlength (List Int)) (rows1)) = count)) (PreH11 : (((@Zlength Int) (lens1)) = count)) (PreH12 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH19 : (PairedPermutation rows rows1 lens lens1)) (PreH20 : (GreedySorted rows1 lens1)) (PreH21 : ((sum (lens1)) = (sum (lens)))) (PreH22 : (output = (ConcatenatedPrefix (rows1) (lens1) (i)))) (PreH23 : (result_length = ((@Zlength Int) (output)))) (PreH24 : ((0 : Int) <= result_length)) (PreH25 : (result_length <= (sum (lens)))) (PreH26 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  EX rows1_2 : (List (List Int)), EX output_2 : (List Int),
  “ (LargestConcatenation rows lens output_2) ”
  &&  (intArray2.full numbers count number_width rows1_2)
  ** (intArray.full result (sum (lens)) output_2)
)

noncomputable def concatenating_numbers_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (flat : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) ,
forall (PreH1 : (count > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 20)) (PreH4 : (1 <= number_width)) (PreH5 : (number_width <= 10)) (PreH6 : (1 <= (sum (lens)))) (PreH7 : ((sum (lens)) <= 200)) (PreH8 : (((@Zlength (List Int)) (rows)) = count)) (PreH9 : (((@Zlength Int) (lens)) = count)) (PreH10 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows)))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens)))) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens)))) (PreH17 : (FlatRows flat rows count number_width)) ,
  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))
|--
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= count) ” &&
  “ ((-1) <= (count - 1)) ” &&
  “ ((count - 1) < count) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens))) ” &&
  “ (FlatRows flat rows count number_width) ” &&
  “ (count > 1) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ (((@Zlength (List Int)) (rows)) = count) ” &&
  “ (((@Zlength Int) (lens)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows) (lens))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows) (lens))) ” &&
  “ (FlatRows flat rows count number_width) ”
  &&  (intArray.full numbers (count * number_width) flat)
  ** (intArray.full lengths count lens)
  ** (intArray.undef_full result (sum (lens)))

noncomputable def concatenating_numbers_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : ((0 : Int) <= (i * number_width))) (PreH2 : (((i * number_width) + number_width) <= (count * number_width))) (PreH3 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH4 : (1 <= count)) (PreH5 : (count <= 20)) (PreH6 : (1 <= number_width)) (PreH7 : (number_width <= 10)) (PreH8 : (1 <= (sum (lens)))) (PreH9 : ((sum (lens)) <= 200)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < count)) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH14 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH16 : (((@Zlength (List Int)) (rows1)) = count)) (PreH17 : (((@Zlength Int) (lens1)) = count)) (PreH18 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH25 : (PairedPermutation rows rows1 lens lens1)) (PreH26 : (GreedySorted rows1 lens1)) (PreH27 : ((sum (lens1)) = (sum (lens)))) (PreH28 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH29 : (result_length = ((@Zlength Int) (output)))) (PreH30 : ((0 : Int) <= result_length)) (PreH31 : (result_length <= (sum (lens)))) (PreH32 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ ((0 : Int) <= (i * number_width)) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens)))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (GreedySorted rows1 lens1) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((lengths + (i * sizeof(INT)))) # Int |-> ((Znth i lens1 (0 : Int))))
  ** (intArray.missing_i lengths i (0 : Int) count lens1)
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))

noncomputable def concatenating_numbers_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full lengths count lens1)
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (j < (Znth i lens1 (0 : Int))) ” &&
  “ ((0 : Int) <= (i * number_width)) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens)))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (GreedySorted rows1 lens1) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((numbers + (((i * number_width) + j) * sizeof(INT)))) # Int |-> ((Znth ((i * number_width) + j) flat1 (0 : Int))))
  ** (intArray.missing_i numbers ((i * number_width) + j) (0 : Int) (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))

noncomputable def concatenating_numbers_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (lens : (List Int)) (numbers : Int) (count : Int) (number_width : Int) (lengths : Int) (result : Int) (rows1 : (List (List Int))) (lens1 : (List Int)) (flat1 : (List Int)) (output : (List Int)) (i : Int) (j : Int) (result_length : Int) ,
forall (PreH1 : (j < (Znth i lens1 (0 : Int)))) (PreH2 : ((0 : Int) <= (i * number_width))) (PreH3 : (((i * number_width) + number_width) <= (count * number_width))) (PreH4 : ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens))))) (PreH5 : (1 <= count)) (PreH6 : (count <= 20)) (PreH7 : (1 <= number_width)) (PreH8 : (number_width <= 10)) (PreH9 : (1 <= (sum (lens)))) (PreH10 : ((sum (lens)) <= 200)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < count)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH15 : (1 <= ((@Znth Int) (i) (lens1) ((0 : Int))))) (PreH16 : (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width)) (PreH17 : (((@Zlength (List Int)) (rows1)) = count)) (PreH18 : (((@Zlength Int) (lens1)) = count)) (PreH19 : ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1)))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) lens1)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1)))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1)))) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1)))) (PreH26 : (PairedPermutation rows rows1 lens lens1)) (PreH27 : (GreedySorted rows1 lens1)) (PreH28 : ((sum (lens1)) = (sum (lens)))) (PreH29 : (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j)))) (PreH30 : (result_length = ((@Zlength Int) (output)))) (PreH31 : ((0 : Int) <= result_length)) (PreH32 : (result_length <= (sum (lens)))) (PreH33 : (FlatRows flat1 rows1 count number_width)) ,
  (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)
  ** (intArray.undef_seg result result_length (sum (lens)))
|--
  “ (j < (Znth i lens1 (0 : Int))) ” &&
  “ ((0 : Int) <= (i * number_width)) ” &&
  “ (((i * number_width) + number_width) <= (count * number_width)) ” &&
  “ ((j < ((@Znth Int) (i) (lens1) ((0 : Int)))) -> (result_length < (sum (lens)))) ” &&
  “ (1 <= count) ” &&
  “ (count <= 20) ” &&
  “ (1 <= number_width) ” &&
  “ (number_width <= 10) ” &&
  “ (1 <= (sum (lens))) ” &&
  “ ((sum (lens)) <= 200) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (i) (lens1) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (lens1) ((0 : Int))) <= number_width) ” &&
  “ (((@Zlength (List Int)) (rows1)) = count) ” &&
  “ (((@Zlength Int) (lens1)) = count) ” &&
  “ ((@Forall Int) ((@Eq Int) (number_width)) ((@List.map (List Int) Int) ((@Zlength Int)) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) lens1) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (number_width)) lens1) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) ((@List.map (List Int) Int) (((@hd Int) ((0 : Int)))) (rows1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) (concatenate_rows (rows1) (lens1))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (9)) (concatenate_rows (rows1) (lens1))) ” &&
  “ (PairedPermutation rows rows1 lens lens1) ” &&
  “ (GreedySorted rows1 lens1) ” &&
  “ ((sum (lens1)) = (sum (lens))) ” &&
  “ (output = (ConcatenatedOutputPrefix (rows1) (lens1) (i) (j))) ” &&
  “ (result_length = ((@Zlength Int) (output))) ” &&
  “ ((0 : Int) <= result_length) ” &&
  “ (result_length <= (sum (lens))) ” &&
  “ (FlatRows flat1 rows1 count number_width) ”
  &&  (((result + (result_length * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg result (result_length + 1) (sum (lens)))
  ** (intArray.full numbers (count * number_width) flat1)
  ** (intArray.full lengths count lens1)
  ** (intArray.seg result (0 : Int) result_length output)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_quicksort_numbers_safety_wit_1 : quicksort_numbers_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_2 : quicksort_numbers_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_3 : quicksort_numbers_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_4 : quicksort_numbers_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_5 : quicksort_numbers_safety_wit_5 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_7 : quicksort_numbers_safety_wit_7 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_8 : quicksort_numbers_safety_wit_8 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_9 : quicksort_numbers_safety_wit_9 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_10 : quicksort_numbers_safety_wit_10 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_11 : quicksort_numbers_safety_wit_11 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_12 : quicksort_numbers_safety_wit_12 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_13 : quicksort_numbers_safety_wit_13 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_14 : quicksort_numbers_safety_wit_14 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_15 : quicksort_numbers_safety_wit_15 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_16 : quicksort_numbers_safety_wit_16 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_17 : quicksort_numbers_safety_wit_17 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_18 : quicksort_numbers_safety_wit_18 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_20 : quicksort_numbers_safety_wit_20 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_21 : quicksort_numbers_safety_wit_21 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_22 : quicksort_numbers_safety_wit_22 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_23 : quicksort_numbers_safety_wit_23 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_24 : quicksort_numbers_safety_wit_24 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_25 : quicksort_numbers_safety_wit_25 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_26 : quicksort_numbers_safety_wit_26 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_27 : quicksort_numbers_safety_wit_27 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_28 : quicksort_numbers_safety_wit_28 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_29 : quicksort_numbers_safety_wit_29 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_30 : quicksort_numbers_safety_wit_30 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_31 : quicksort_numbers_safety_wit_31 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_32 : quicksort_numbers_safety_wit_32 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_33 : quicksort_numbers_safety_wit_33 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_34 : quicksort_numbers_safety_wit_34 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_35 : quicksort_numbers_safety_wit_35 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_36 : quicksort_numbers_safety_wit_36 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_37 : quicksort_numbers_safety_wit_37 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_38 : quicksort_numbers_safety_wit_38 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_39 : quicksort_numbers_safety_wit_39 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_40 : quicksort_numbers_safety_wit_40 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_41 : quicksort_numbers_safety_wit_41 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_42 : quicksort_numbers_safety_wit_42 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_43 : quicksort_numbers_safety_wit_43 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_44 : quicksort_numbers_safety_wit_44 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_45 : quicksort_numbers_safety_wit_45 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_46 : quicksort_numbers_safety_wit_46 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_47 : quicksort_numbers_safety_wit_47 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_48 : quicksort_numbers_safety_wit_48 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_49 : quicksort_numbers_safety_wit_49 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_50 : quicksort_numbers_safety_wit_50 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_51 : quicksort_numbers_safety_wit_51 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_52 : quicksort_numbers_safety_wit_52 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_53 : quicksort_numbers_safety_wit_53 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_54 : quicksort_numbers_safety_wit_54 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_55 : quicksort_numbers_safety_wit_55 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_56 : quicksort_numbers_safety_wit_56 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_57 : quicksort_numbers_safety_wit_57 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_10 : quicksort_numbers_entail_wit_10 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_1 : quicksort_numbers_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_2 : quicksort_numbers_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_3 : quicksort_numbers_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_4 : quicksort_numbers_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_5 : quicksort_numbers_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_6 : quicksort_numbers_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_7 : quicksort_numbers_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_8 : quicksort_numbers_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_9 : quicksort_numbers_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_10 : quicksort_numbers_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_11 : quicksort_numbers_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_12 : quicksort_numbers_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_13 : quicksort_numbers_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_14 : quicksort_numbers_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_15 : quicksort_numbers_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_16 : quicksort_numbers_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_17 : quicksort_numbers_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_18 : quicksort_numbers_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_19 : quicksort_numbers_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_20 : quicksort_numbers_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_21 : quicksort_numbers_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_22 : quicksort_numbers_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_23 : quicksort_numbers_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_24 : quicksort_numbers_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_1 : concatenating_numbers_safety_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_2 : concatenating_numbers_safety_wit_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_3 : concatenating_numbers_safety_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_4 : concatenating_numbers_safety_wit_4 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_5 : concatenating_numbers_safety_wit_5 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_6 : concatenating_numbers_safety_wit_6 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_7 : concatenating_numbers_safety_wit_7 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_8 : concatenating_numbers_safety_wit_8 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_9 : concatenating_numbers_safety_wit_9 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_10 : concatenating_numbers_safety_wit_10 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_11 : concatenating_numbers_safety_wit_11 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_12 : concatenating_numbers_safety_wit_12 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_13 : concatenating_numbers_safety_wit_13 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_14 : concatenating_numbers_safety_wit_14 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_15 : concatenating_numbers_safety_wit_15 (programVariables := programVariables)
  proof_of_concatenating_numbers_safety_wit_16 : concatenating_numbers_safety_wit_16 (programVariables := programVariables)
  proof_of_concatenating_numbers_partial_solve_wit_1 : concatenating_numbers_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_partial_solve_wit_2 : concatenating_numbers_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_partial_solve_wit_3 : concatenating_numbers_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_partial_solve_wit_4 : concatenating_numbers_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_6 : quicksort_numbers_safety_wit_6 (programVariables := programVariables)
  proof_of_quicksort_numbers_safety_wit_19 : quicksort_numbers_safety_wit_19 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_1 : quicksort_numbers_entail_wit_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_2 : quicksort_numbers_entail_wit_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_3_1 : quicksort_numbers_entail_wit_3_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_3_2 : quicksort_numbers_entail_wit_3_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_4_1 : quicksort_numbers_entail_wit_4_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_4_2 : quicksort_numbers_entail_wit_4_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_5 : quicksort_numbers_entail_wit_5 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_6_1 : quicksort_numbers_entail_wit_6_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_6_2 : quicksort_numbers_entail_wit_6_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_7 : quicksort_numbers_entail_wit_7 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_8 : quicksort_numbers_entail_wit_8 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_9_1 : quicksort_numbers_entail_wit_9_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_9_2 : quicksort_numbers_entail_wit_9_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_11 : quicksort_numbers_entail_wit_11 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_12 : quicksort_numbers_entail_wit_12 (programVariables := programVariables)
  proof_of_quicksort_numbers_entail_wit_13 : quicksort_numbers_entail_wit_13 (programVariables := programVariables)
  proof_of_quicksort_numbers_return_wit_1 : quicksort_numbers_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_numbers_return_wit_2 : quicksort_numbers_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_numbers_return_wit_3 : quicksort_numbers_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_numbers_return_wit_4 : quicksort_numbers_return_wit_4 (programVariables := programVariables)
  proof_of_quicksort_numbers_partial_solve_wit_23_pure : quicksort_numbers_partial_solve_wit_23_pure (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_1 : concatenating_numbers_entail_wit_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_2_1 : concatenating_numbers_entail_wit_2_1 (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_2_2 : concatenating_numbers_entail_wit_2_2 (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_3 : concatenating_numbers_entail_wit_3 (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_4 : concatenating_numbers_entail_wit_4 (programVariables := programVariables)
  proof_of_concatenating_numbers_entail_wit_5 : concatenating_numbers_entail_wit_5 (programVariables := programVariables)
  proof_of_concatenating_numbers_return_wit_1 : concatenating_numbers_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.concatenating_numbers.concatenating_numbers_goal
