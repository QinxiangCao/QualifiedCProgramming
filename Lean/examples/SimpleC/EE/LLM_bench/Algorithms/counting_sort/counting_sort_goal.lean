import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program
import SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance counting_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) ,
  ((( &( "value" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "output" ) ) 100)
  ** (intArray.undef_full ( &( "count" ) ) 100)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH5 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH6 : ((0 : Int) <= value)) (PreH7 : (value <= 100)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH10 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH11 : (CountingZeroedPrefix count_mixed value)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((value + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (value + 1)) ”

noncomputable def sort_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 counts)
  ** (intArray.full a n input)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) ”

noncomputable def sort_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 counts)
  ** (intArray.full a n input)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n input)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n input)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  ((( &( "value" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH5 : (((@Zlength Int) (positions)) = 100)) (PreH6 : (1 <= value)) (PreH7 : (value <= 100)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH12 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingCumulativeState input positions value)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def sort_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) ”
)

noncomputable def sort_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= INT_MAX) ”

noncomputable def sort_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((INT_MIN) <= ((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) ”

noncomputable def sort_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((value - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (value - 1)) ”

noncomputable def sort_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((value + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (value + 1)) ”

noncomputable def sort_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "value" ) )) # Int |-> (value))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def sort_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (((@Zlength Int) (positions)) = 100)) (PreH6 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH7 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH13 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH16 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH18 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH3 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH4 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "value" ) )) # Int |-> (((@Znth Int) (i) (input) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) ”

noncomputable def sort_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH3 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH4 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** ((( &( "value" ) )) # Int |-> (((@Znth Int) (i) (input) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed)))
  ** (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def sort_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed)))
  ** (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH17 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) ,
  (intArray.undef_full ( &( "output" ) ) 100)
  ** (intArray.undef_full ( &( "count" ) ) 100)
  ** (intArray.full a n input)
|--
  EX output_mixed : (List (Option Int)), EX count_mixed : (List (Option Int)),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength (Option Int)) (count_mixed)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingZeroedPrefix count_mixed (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) ,
  (intArray.undef_full ( &( "output" ) ) 100)
  ** (intArray.undef_full ( &( "count" ) ) 100)
|--
  EX output_mixed : (List (Option Int)), EX count_mixed : (List (Option Int)),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength (Option Int)) (count_mixed)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingZeroedPrefix count_mixed (0 : Int)) ”
  &&  (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
)

noncomputable def sort_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.mixed_full ( &( "count" ) ) 100 ((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  EX output_mixed_2 : (List (Option Int)), EX count_mixed_2 : (List (Option Int)),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ (((@Zlength (Option Int)) (count_mixed_2)) = 100) ” &&
  “ ((0 : Int) <= (value + 1)) ” &&
  “ ((value + 1) <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed_2) ” &&
  “ (CountingZeroedPrefix count_mixed_2 (value + 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed_2)
) ∨
(
forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  TT && emp 
|--
  “ (CountingZeroedPrefix ((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)) (value + 1)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)))) = 100) ”
  &&  emp
)

noncomputable def sort_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (CountingZeroedPrefix ((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)) (value + 1))

noncomputable def sort_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (value) (((@Option.some Int) ((0 : Int)))) (count_mixed)))) = 100)

noncomputable def sort_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  EX output_mixed_2 : (List (Option Int)), EX counts : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed_2) ” &&
  “ (CountingHistogramPrefix input counts (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 counts)
) ∨
(
forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  EX counts : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingHistogramPrefix input counts (0 : Int)) ”
  &&  (intArray.full ( &( "count" ) ) 100 counts)
)

noncomputable def sort_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
|--
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int))) ” &&
  “ ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingHistogramPrefix input counts i) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
) ∨
(
forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Int) (input)) = n)) (PreH9 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Int) (counts)) = 100)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH18 : (CountingHistogramPrefix input counts i)) ,
  TT && emp 
|--
  “ ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ”
  &&  emp
)

noncomputable def sort_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Int) (input)) = n)) (PreH9 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Int) (counts)) = 100)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH18 : (CountingHistogramPrefix input counts i)) ,
  ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)

noncomputable def sort_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Int) (input)) = n)) (PreH9 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Int) (counts)) = 100)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH18 : (CountingHistogramPrefix input counts i)) ,
  ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))

noncomputable def sort_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Int) (input)) = n)) (PreH9 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Int) (counts)) = 100)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH18 : (CountingHistogramPrefix input counts i)) ,
  ((Znth i input (0 : Int)) < 100)

noncomputable def sort_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Int) (input)) = n)) (PreH9 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH10 : (((@Zlength Int) (counts)) = 100)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH17 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH18 : (CountingHistogramPrefix input counts i)) ,
  ((0 : Int) <= (Znth i input (0 : Int)))

noncomputable def sort_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  EX output_mixed_2 : (List (Option Int)), EX counts_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ (((@Zlength Int) (counts_2)) = 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) counts_2) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed_2) ” &&
  “ (CountingHistogramPrefix input counts_2 (i + 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 counts_2)
) ∨
(
forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  TT && emp 
|--
  “ (CountingHistogramPrefix input ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)) (i + 1)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))) = 100) ”
  &&  emp
)

noncomputable def sort_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (CountingHistogramPrefix input ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)) (i + 1))

noncomputable def sort_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))

noncomputable def sort_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))

noncomputable def sort_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((Znth i input (0 : Int))) (((Znth (Znth i input (0 : Int)) counts (0 : Int)) + 1)) (counts)))) = 100)

noncomputable def sort_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
|--
  EX output_mixed_2 : (List (Option Int)), EX positions : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((1 < 100) -> (((Znth 1 positions (0 : Int)) + (Znth (1 - 1) positions (0 : Int))) <= n)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed_2) ” &&
  “ (CountingCumulativeState input positions 1) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 positions)
) ∨
(
forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  TT && emp 
|--
  “ (CountingCumulativeState input counts 1) ” &&
  “ ((1 < 100) -> (((Znth 1 counts (0 : Int)) + (Znth (1 - 1) counts (0 : Int))) <= n)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counts) ”
  &&  emp
)

noncomputable def sort_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  (CountingCumulativeState input counts 1)

noncomputable def sort_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  ((1 < 100) -> (((Znth 1 counts (0 : Int)) + (Znth (1 - 1) counts (0 : Int))) <= n))

noncomputable def sort_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (counts)) = 100)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH13 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH14 : (CountingHistogramPrefix input counts i)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (n)) counts)

noncomputable def sort_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  EX output_mixed_2 : (List (Option Int)), EX positions_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ (((@Zlength Int) (positions_2)) = 100) ” &&
  “ (1 <= (value + 1)) ” &&
  “ ((value + 1) <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions_2) ” &&
  “ (((value + 1) < 100) -> (((Znth (value + 1) positions_2 (0 : Int)) + (Znth ((value + 1) - 1) positions_2 (0 : Int))) <= n)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed_2) ” &&
  “ (CountingCumulativeState input positions_2 (value + 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 positions_2)
) ∨
(
forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  TT && emp 
|--
  “ (CountingCumulativeState input ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (value + 1)) ” &&
  “ (((value + 1) < 100) -> (((Znth (value + 1) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (0 : Int)) + (Znth ((value + 1) - 1) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (0 : Int))) <= n)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))) = 100) ”
  &&  emp
)

noncomputable def sort_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (CountingCumulativeState input ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (value + 1))

noncomputable def sort_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (((value + 1) < 100) -> (((Znth (value + 1) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (0 : Int)) + (Znth ((value + 1) - 1) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)) (0 : Int))) <= n))

noncomputable def sort_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (n)) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))

noncomputable def sort_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))

noncomputable def sort_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (((@Zlength Int) (((@replace_Znth Int) (value) (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int)))) (positions)))) = 100)

noncomputable def sort_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  EX positions_2 : (List Int), EX bucket_ends : (List Int), EX output_mixed_2 : (List (Option Int)), EX sorted : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions_2)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions_2) ” &&
  “ (((n - 1) >= (0 : Int)) -> (1 <= (Znth (Znth (n - 1) input (0 : Int)) positions_2 (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed_2))) ” &&
  “ (CountingPlacementProgress input positions_2 bucket_ends output_mixed_2 sorted (n - 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 positions_2)
) ∨
(
forall (input : (List Int)) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value >= 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  TT && emp 
|--
  EX bucket_ends : (List Int),
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ ((-1) <= (((@Zlength Int) (input)) - 1)) ” &&
  “ ((((@Zlength Int) (input)) - 1) < ((@Zlength Int) (input))) ” &&
  “ (((((@Zlength Int) (input)) - 1) >= (0 : Int)) -> (1 <= (Znth (Znth (((@Zlength Int) (input)) - 1) input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (((@Zlength Int) (input))) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed input (((@Zlength Int) (input)) - 1)) ”
  &&  emp
)

noncomputable def sort_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH17 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full a n input)
  ** ((( &( "value" ) )) # Int |-> ((Znth i input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) = ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  ((( &( "value" ) )) # Int |-> (((@Znth Int) (i) (input) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
) ∨
(
forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input (0 : Int)) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input (0 : Int)) >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  TT && emp 
|--
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ”
  &&  emp
)

noncomputable def sort_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input (0 : Int)) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input (0 : Int)) >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)

noncomputable def sort_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input (0 : Int)) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input (0 : Int)) >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (((@Znth Int) (i) (input) ((0 : Int))) < 100)

noncomputable def sort_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : ((Znth i input (0 : Int)) <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (n >= INT_MIN)) (PreH6 : ((Znth i input (0 : Int)) >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))

noncomputable def sort_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH3 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH4 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** ((( &( "value" ) )) # Int |-> (((@Znth Int) (i) (input) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100) ” &&
  “ (i <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  ((( &( "value" ) )) # Int |-> (((@Znth Int) (i) (input) ((0 : Int)))))
  ** (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
) ∨
(
forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Int) (i) (input) ((0 : Int))) >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  TT && emp 
|--
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100) ” &&
  “ ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int)))) ”
  &&  emp
)

noncomputable def sort_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Int) (i) (input) ((0 : Int))) >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)

noncomputable def sort_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (((@Znth Int) (i) (input) ((0 : Int))) >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))

noncomputable def sort_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.mixed_full ( &( "output" ) ) 100 ((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed)))
  ** (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** (intArray.full a n input)
|--
  EX positions_2 : (List Int), EX bucket_ends_2 : (List Int), EX output_mixed_2 : (List (Option Int)), EX sorted_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (positions_2)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends_2)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed_2)) = 100) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted_2) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions_2) ” &&
  “ (((i - 1) >= (0 : Int)) -> (1 <= (Znth (Znth (i - 1) input (0 : Int)) positions_2 (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed_2))) ” &&
  “ (CountingPlacementProgress input positions_2 bucket_ends_2 output_mixed_2 sorted_2 (i - 1)) ”
  &&  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed_2)
  ** (intArray.full ( &( "count" ) ) 100 positions_2)
) ∨
(
forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  TT && emp 
|--
  EX bucket_ends_2 : (List Int),
  “ (((@Zlength Int) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends_2)) = 100) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed)))) = 100) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < ((@Zlength Int) (input))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (((@Zlength Int) (input)))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions))) ” &&
  “ (((i - 1) >= (0 : Int)) -> (1 <= (Znth (Znth (i - 1) input (0 : Int)) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (((@Zlength Int) (input))) (100) (((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed))))) ” &&
  “ (CountingPlacementProgress input ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) bucket_ends_2 ((@replace_Znth (Option Int)) ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))) (((@Option.some Int) (((@Znth Int) (i) (input) ((0 : Int)))))) (output_mixed)) input (i - 1)) ”
  &&  emp
)

noncomputable def sort_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH17 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  EX sorted_2 : (List Int), EX live : (List Int), EX bucket_starts : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (live)) = n) ” &&
  “ (((@Zlength Int) (bucket_starts)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted_2) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted_2) ” &&
  “ (CountingSorted input sorted_2) ” &&
  “ (CountingCopyProgress input sorted_2 live (0 : Int)) ”
  &&  (intArray.full a n live)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted_2)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
) ∨
(
forall (input : (List Int)) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH17 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  EX sorted_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted_2) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted_2) ” &&
  “ (CountingSorted input sorted_2) ” &&
  “ (CountingCopyProgress input sorted_2 input (0 : Int)) ”
  &&  (intArray.seg ( &( "output" ) ) (0 : Int) n sorted_2)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
)

noncomputable def sort_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  EX sorted_2 : (List Int), EX live_2 : (List Int), EX bucket_starts_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (((@Zlength Int) (live_2)) = n) ” &&
  “ (((@Zlength Int) (bucket_starts_2)) = 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted_2) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted_2) ” &&
  “ (CountingSorted input sorted_2) ” &&
  “ (CountingCopyProgress input sorted_2 live_2 (i + 1)) ”
  &&  (intArray.full a n live_2)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted_2)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts_2)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  TT && emp 
|--
  “ (CountingCopyProgress input sorted ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)) (i + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)))) = n) ”
  &&  emp
)

noncomputable def sort_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (CountingCopyProgress input sorted ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)) (i + 1))

noncomputable def sort_entail_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) sorted (0 : Int))) (live)))) = n)

noncomputable def sort_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.full a n live)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  EX sorted_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (CountingSorted input sorted_2) ”
  &&  (intArray.full a n sorted_2)
  ** (intArray.undef_full ( &( "output" ) ) 100)
  ** (intArray.undef_full ( &( "count" ) ) 100)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
|--
  “ (CountingSorted input live) ”
  &&  (intArray.undef_full ( &( "output" ) ) 100)
)

noncomputable def sort_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
|--
  “ (CountingSorted input live) ”

noncomputable def sort_entail_wit_14_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
|--
  (intArray.undef_full ( &( "output" ) ) 100)

noncomputable def sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (CountingSorted input sorted)) ,
  (intArray.full a n sorted)
|--
  EX output : (List Int),
  “ (Permutation input output) ” &&
  “ (increasing output) ”
  &&  (intArray.full a n output)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (CountingSorted input sorted)) ,
  TT && emp 
|--
  “ (increasing sorted) ” &&
  “ (Permutation input sorted) ”
  &&  emp
)

noncomputable def sort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (CountingSorted input sorted)) ,
  (increasing sorted)

noncomputable def sort_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Int) (input)) = n)) (PreH4 : (((@Zlength Int) (sorted)) = n)) (PreH5 : (CountingSorted input sorted)) ,
  (Permutation input sorted)

noncomputable def sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (count_mixed : (List (Option Int))) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength (Option Int)) (count_mixed)) = 100)) (PreH7 : ((0 : Int) <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH12 : (CountingZeroedPrefix count_mixed value)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.mixed_full ( &( "count" ) ) 100 count_mixed)
|--
  “ (value < 100) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength (Option Int)) (count_mixed)) = 100) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingZeroedPrefix count_mixed value) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "count" ) ) value (0 : Int) 100 count_mixed)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
|--
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int))) ” &&
  “ ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingHistogramPrefix input counts i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)

noncomputable def sort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 counts)
|--
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int))) ” &&
  “ ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingHistogramPrefix input counts i) ”
  &&  (((( &( "count" ) ) + ((Znth i input (0 : Int)) * sizeof(INT)))) # Int |-> ((Znth (Znth i input (0 : Int)) counts (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) (Znth i input (0 : Int)) (0 : Int) 100 counts)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (counts : (List Int)) (output_mixed : (List (Option Int))) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (Znth i input (0 : Int)))) (PreH2 : ((Znth i input (0 : Int)) < 100)) (PreH3 : ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int)))) (PreH4 : ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH12 : (((@Zlength Int) (counts)) = 100)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH16 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH19 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH20 : (CountingHistogramPrefix input counts i)) ,
  (intArray.full ( &( "count" ) ) 100 counts)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) < 100) ” &&
  “ ((0 : Int) <= (Znth (Znth i input (0 : Int)) counts (0 : Int))) ” &&
  “ ((Znth (Znth i input (0 : Int)) counts (0 : Int)) < 100) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (counts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingHistogramPrefix input counts i) ”
  &&  (((( &( "count" ) ) + ((Znth i input (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "count" ) ) (Znth i input (0 : Int)) (0 : Int) 100 counts)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ (value < 100) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (1 <= value) ” &&
  “ (value <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingCumulativeState input positions value) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int |-> ((Znth value positions (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) value (0 : Int) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (value < 100) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (1 <= value) ” &&
  “ (value <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingCumulativeState input positions value) ”
  &&  (((( &( "count" ) ) + ((value - 1) * sizeof(INT)))) # Int |-> ((Znth (value - 1) positions (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) (value - 1) (0 : Int) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (output_mixed : (List (Option Int))) (positions : (List Int)) (value : Int) ,
forall (PreH1 : (value < 100)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (1 <= value)) (PreH8 : (value <= 100)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH13 : ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n))) (PreH14 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed)) (PreH15 : (CountingCumulativeState input positions value)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ (value < 100) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (1 <= value) ” &&
  “ (value <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((value < 100) -> (((Znth value positions (0 : Int)) + (Znth (value - 1) positions (0 : Int))) <= n)) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) output_mixed) ” &&
  “ (CountingCumulativeState input positions value) ”
  &&  (((( &( "count" ) ) + (value * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "count" ) ) value (0 : Int) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (positions)) = 100)) (PreH7 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH8 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH14 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH17 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH18 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH19 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)

noncomputable def sort_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH3 : (((@Znth Int) (i) (input) ((0 : Int))) = ((@Znth Int) (i) (input) ((0 : Int))))) (PreH4 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH5 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (i >= (0 : Int))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@Zlength Int) (input)) = n)) (PreH12 : (((@Zlength Int) (sorted)) = n)) (PreH13 : (((@Zlength Int) (positions)) = 100)) (PreH14 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH15 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH16 : ((-1) <= i)) (PreH17 : (i < n)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH19 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH21 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH24 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH25 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH26 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 positions)
|--
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  (((( &( "count" ) ) + (((@Znth Int) (i) (input) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) ((@Znth Int) (i) (input) ((0 : Int))) (0 : Int) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH2 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH3 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH4 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@Zlength Int) (input)) = n)) (PreH11 : (((@Zlength Int) (sorted)) = n)) (PreH12 : (((@Zlength Int) (positions)) = 100)) (PreH13 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH14 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH15 : ((-1) <= i)) (PreH16 : (i < n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH20 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH23 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH24 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH25 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  (((( &( "count" ) ) + (((@Znth Int) (i) (input) ((0 : Int))) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "count" ) ) ((@Znth Int) (i) (input) ((0 : Int))) (0 : Int) 100 positions)
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100) ” &&
  “ (i <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  (((( &( "count" ) ) + (((@Znth Int) (i) (input) ((0 : Int))) * sizeof(INT)))) # Int |-> ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) ((@Znth Int) (i) (input) ((0 : Int))) (0 : Int) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)

noncomputable def sort_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (positions : (List Int)) (bucket_ends : (List Int)) (output_mixed : (List (Option Int))) (sorted : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))))) (PreH2 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100)) (PreH3 : (i <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int))))) (PreH6 : (((@Znth Int) (i) (input) ((0 : Int))) < 100)) (PreH7 : (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))))) (PreH8 : (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@Zlength Int) (input)) = n)) (PreH15 : (((@Zlength Int) (sorted)) = n)) (PreH16 : (((@Zlength Int) (positions)) = 100)) (PreH17 : (((@Zlength Int) (bucket_ends)) = 100)) (PreH18 : (((@Zlength (Option Int)) (output_mixed)) = 100)) (PreH19 : ((-1) <= i)) (PreH20 : (i < n)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH22 : ((@Forall Int) ((GT.gt (α := Int)) (100)) input)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH24 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (n)) positions)) (PreH27 : ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int))))) (PreH28 : ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed)))) (PreH29 : (CountingPlacementProgress input positions bucket_ends output_mixed sorted i)) ,
  (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** (intArray.full a n input)
  ** (intArray.mixed_full ( &( "output" ) ) 100 output_mixed)
|--
  “ ((0 : Int) <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) ((((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) - 1)) (positions))) ((0 : Int))) < 100) ” &&
  “ (i <= INT_MAX) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((@Znth Int) (i) (input) ((0 : Int)))) ” &&
  “ (((@Znth Int) (i) (input) ((0 : Int))) < 100) ” &&
  “ (1 <= ((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int)))) ” &&
  “ (((@Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (positions) ((0 : Int))) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (positions)) = 100) ” &&
  “ (((@Zlength Int) (bucket_ends)) = 100) ” &&
  “ (((@Zlength (Option Int)) (output_mixed)) = 100) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) positions) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) positions) ” &&
  “ ((i >= (0 : Int)) -> (1 <= (Znth (Znth i input (0 : Int)) positions (0 : Int)))) ” &&
  “ ((@Forall (Option Int)) ((@Eq (Option Int)) ((@Option.none Int))) ((@sublist (Option Int)) (n) (100) (output_mixed))) ” &&
  “ (CountingPlacementProgress input positions bucket_ends output_mixed sorted i) ”
  &&  (((( &( "output" ) ) + ((Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int)) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "output" ) ) (Znth ((@Znth Int) (i) (input) ((0 : Int))) ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)) (0 : Int)) (0 : Int) 100 output_mixed)
  ** (intArray.full ( &( "count" ) ) 100 ((@replace_Znth Int) (((@Znth Int) (i) (input) ((0 : Int)))) (((Znth ((@Znth Int) (i) (input) ((0 : Int))) positions (0 : Int)) - 1)) (positions)))
  ** (intArray.full a n input)

noncomputable def sort_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.full a n live)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (live)) = n) ” &&
  “ (((@Zlength Int) (bucket_starts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ (CountingSorted input sorted) ” &&
  “ (CountingCopyProgress input sorted live i) ”
  &&  (((( &( "output" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) sorted (0 : Int))))
  ** (intArray.missing_i ( &( "output" ) ) i (0 : Int) n sorted)
  ** (intArray.full a n live)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)

noncomputable def sort_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (live : (List Int)) (bucket_starts : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Int) (input)) = n)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (((@Zlength Int) (live)) = n)) (PreH7 : (((@Zlength Int) (bucket_starts)) = 100)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted)) (PreH12 : (CountingSorted input sorted)) (PreH13 : (CountingCopyProgress input sorted live i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.full a n live)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 100) ” &&
  “ (((@Zlength Int) (input)) = n) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (((@Zlength Int) (live)) = n) ” &&
  “ (((@Zlength Int) (bucket_starts)) = 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) sorted) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100)) sorted) ” &&
  “ (CountingSorted input sorted) ” &&
  “ (CountingCopyProgress input sorted live i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n live)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n sorted)
  ** (intArray.undef_seg ( &( "output" ) ) n 100)
  ** (intArray.full ( &( "count" ) ) 100 bucket_starts)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sort_safety_wit_1 : sort_safety_wit_1 (programVariables := programVariables)
  proof_of_sort_safety_wit_2 : sort_safety_wit_2 (programVariables := programVariables)
  proof_of_sort_safety_wit_3 : sort_safety_wit_3 (programVariables := programVariables)
  proof_of_sort_safety_wit_4 : sort_safety_wit_4 (programVariables := programVariables)
  proof_of_sort_safety_wit_5 : sort_safety_wit_5 (programVariables := programVariables)
  proof_of_sort_safety_wit_6 : sort_safety_wit_6 (programVariables := programVariables)
  proof_of_sort_safety_wit_7 : sort_safety_wit_7 (programVariables := programVariables)
  proof_of_sort_safety_wit_8 : sort_safety_wit_8 (programVariables := programVariables)
  proof_of_sort_safety_wit_9 : sort_safety_wit_9 (programVariables := programVariables)
  proof_of_sort_safety_wit_10 : sort_safety_wit_10 (programVariables := programVariables)
  proof_of_sort_safety_wit_11 : sort_safety_wit_11 (programVariables := programVariables)
  proof_of_sort_safety_wit_12 : sort_safety_wit_12 (programVariables := programVariables)
  proof_of_sort_safety_wit_14 : sort_safety_wit_14 (programVariables := programVariables)
  proof_of_sort_safety_wit_15 : sort_safety_wit_15 (programVariables := programVariables)
  proof_of_sort_safety_wit_16 : sort_safety_wit_16 (programVariables := programVariables)
  proof_of_sort_safety_wit_17 : sort_safety_wit_17 (programVariables := programVariables)
  proof_of_sort_safety_wit_18 : sort_safety_wit_18 (programVariables := programVariables)
  proof_of_sort_safety_wit_19 : sort_safety_wit_19 (programVariables := programVariables)
  proof_of_sort_safety_wit_20 : sort_safety_wit_20 (programVariables := programVariables)
  proof_of_sort_safety_wit_21 : sort_safety_wit_21 (programVariables := programVariables)
  proof_of_sort_safety_wit_22 : sort_safety_wit_22 (programVariables := programVariables)
  proof_of_sort_safety_wit_23 : sort_safety_wit_23 (programVariables := programVariables)
  proof_of_sort_safety_wit_24 : sort_safety_wit_24 (programVariables := programVariables)
  proof_of_sort_safety_wit_25 : sort_safety_wit_25 (programVariables := programVariables)
  proof_of_sort_safety_wit_26 : sort_safety_wit_26 (programVariables := programVariables)
  proof_of_sort_safety_wit_27 : sort_safety_wit_27 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_1 : sort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_2 : sort_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_3 : sort_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_4 : sort_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_5 : sort_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_6 : sort_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_7 : sort_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_8 : sort_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_9 : sort_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_10 : sort_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_11 : sort_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_12 : sort_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_13 : sort_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_sort_partial_solve_wit_14 : sort_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_sort_safety_wit_13 : sort_safety_wit_13 (programVariables := programVariables)
  proof_of_sort_entail_wit_1 : sort_entail_wit_1 (programVariables := programVariables)
  proof_of_sort_entail_wit_2 : sort_entail_wit_2 (programVariables := programVariables)
  proof_of_sort_entail_wit_3 : sort_entail_wit_3 (programVariables := programVariables)
  proof_of_sort_entail_wit_4 : sort_entail_wit_4 (programVariables := programVariables)
  proof_of_sort_entail_wit_5 : sort_entail_wit_5 (programVariables := programVariables)
  proof_of_sort_entail_wit_6 : sort_entail_wit_6 (programVariables := programVariables)
  proof_of_sort_entail_wit_7 : sort_entail_wit_7 (programVariables := programVariables)
  proof_of_sort_entail_wit_8 : sort_entail_wit_8 (programVariables := programVariables)
  proof_of_sort_entail_wit_9 : sort_entail_wit_9 (programVariables := programVariables)
  proof_of_sort_entail_wit_10 : sort_entail_wit_10 (programVariables := programVariables)
  proof_of_sort_entail_wit_11 : sort_entail_wit_11 (programVariables := programVariables)
  proof_of_sort_entail_wit_12 : sort_entail_wit_12 (programVariables := programVariables)
  proof_of_sort_entail_wit_13 : sort_entail_wit_13 (programVariables := programVariables)
  proof_of_sort_entail_wit_14 : sort_entail_wit_14 (programVariables := programVariables)
  proof_of_sort_return_wit_1 : sort_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.counting_sort.counting_sort_goal
