import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program
import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bucket_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  ((( &( "max_value" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full a n input)
  ** ((( &( "max_value" ) )) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "max_value" ) )) # Int |-> ((Znth i input (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "max_value" ) )) # Int |-> ((Znth i input (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  ((( &( "exponent" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "count" ) ) 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** (intArray.full a n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH9 : (PrefixMaximum input n max_value)) (PreH10 : (DecimalExponent exponent)) (PreH11 : (RadixPassState input current exponent)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
|--
  “ ((max_value ≠ (INT_MIN)) ∨ (exponent ≠ (-1))) ” &&
  “ (exponent ≠ (0 : Int)) ”

noncomputable def sort_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 1000000000)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH9 : (PrefixMaximum input n max_value)) (PreH10 : (DecimalExponent exponent)) (PreH11 : (RadixPassState input current exponent)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= digit)) (PreH9 : (digit <= 10)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) digit 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def sort_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) digit 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (intArray.seg ( &( "count" ) ) (0 : Int) (digit + 1) (zero_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "count" ) ) (digit + 1) 10)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((digit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (digit + 1)) ”

noncomputable def sort_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (intArray.seg ( &( "count" ) ) (0 : Int) (digit + 1) (zero_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "count" ) ) (digit + 1) 10)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) digit 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Z.quot (Znth i current (0 : Int)) exponent) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def sort_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth i current (0 : Int)) ≠ (INT_MIN)) ∨ (exponent ≠ (-1))) ” &&
  “ (exponent ≠ (0 : Int)) ”

noncomputable def sort_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def sort_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth digit counts (0 : Int)) + 1)) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth digit counts (0 : Int)) + 1)) ”
)

noncomputable def sort_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def sort_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((INT_MIN) <= ((Znth digit counts (0 : Int)) + 1)) ”

noncomputable def sort_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : (1 <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (DigitPrefixTotals histogram totals digit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def sort_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) ”
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) ”
)

noncomputable def sort_safety_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int))) <= INT_MAX) ”

noncomputable def sort_safety_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((INT_MIN) <= ((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) ”

noncomputable def sort_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((digit - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (digit - 1)) ”

noncomputable def sort_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((digit + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (digit + 1)) ”

noncomputable def sort_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def sort_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (((Z.quot (Znth i current (0 : Int)) exponent) ≠ (INT_MIN)) ∨ (10 ≠ (-1))) ” &&
  “ (10 ≠ (0 : Int)) ”

noncomputable def sort_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (((Znth i current (0 : Int)) ≠ (INT_MIN)) ∨ (exponent ≠ (-1))) ” &&
  “ (exponent ≠ (0 : Int)) ”

noncomputable def sort_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** ((( &( "digit" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def sort_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> (((@Znth Int) (digit) (counters) ((0 : Int)))))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) ”

noncomputable def sort_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "digit" ) )) # Int |-> (digit))
  ** (intArray.full a n current)
  ** (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> (((@Znth Int) (digit) (counters) ((0 : Int)))))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  (intArray.mixed_full ( &( "output" ) ) 1000 ((@replace_Znth (Option Int)) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (((@Option.some Int) ((Znth i current (0 : Int))))) (mixed_output)))
  ** (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (counters)))
  ** (intArray.full a n current)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def sort_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  (intArray.mixed_full ( &( "output" ) ) 1000 ((@replace_Znth (Option Int)) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (((@Option.some Int) ((Znth i current (0 : Int))))) (mixed_output)))
  ** (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (counters)))
  ** (intArray.full a n current)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) pass_output (0 : Int))) (working)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) pass_output (0 : Int))) (working)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ ((exponent * 10) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (exponent * 10)) ”

noncomputable def sort_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "max_value" ) )) # Int |-> (max_value))
  ** ((( &( "exponent" ) )) # Int |-> (exponent))
  ** (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def sort_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (intArray.full a n input)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) input (0 : Int))) ” &&
  “ ((Znth (0 : Int) input (0 : Int)) <= 999999999) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ” &&
  “ (PrefixMaximum input 1 (Znth (0 : Int) input (0 : Int))) ”
  &&  (intArray.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  TT && emp 
|--
  “ (PrefixMaximum input 1 (Znth (0 : Int) input (0 : Int))) ” &&
  “ ((Znth (0 : Int) input (0 : Int)) <= 999999999) ” &&
  “ ((0 : Int) <= (Znth (0 : Int) input (0 : Int))) ”
  &&  emp
)

noncomputable def sort_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (PrefixMaximum input 1 (Znth (0 : Int) input (0 : Int)))

noncomputable def sort_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  ((Znth (0 : Int) input (0 : Int)) <= 999999999)

noncomputable def sort_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  ((0 : Int) <= (Znth (0 : Int) input (0 : Int)))

noncomputable def sort_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 999999999) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ” &&
  “ (PrefixMaximum input (i + 1) (Znth i input (0 : Int))) ”
  &&  (intArray.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  TT && emp 
|--
  “ (PrefixMaximum input (i + 1) (Znth i input (0 : Int))) ” &&
  “ ((Znth i input (0 : Int)) <= 999999999) ”
  &&  emp
)

noncomputable def sort_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (PrefixMaximum input (i + 1) (Znth i input (0 : Int)))

noncomputable def sort_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  ((Znth i input (0 : Int)) <= 999999999)

noncomputable def sort_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ” &&
  “ (PrefixMaximum input (i + 1) max_value) ”
  &&  (intArray.full a n input)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  TT && emp 
|--
  “ (PrefixMaximum input (i + 1) max_value) ”
  &&  emp
)

noncomputable def sort_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) <= max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (PrefixMaximum input (i + 1) max_value)

noncomputable def sort_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  (intArray.undef_full ( &( "count" ) ) 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.full a n input)
|--
  EX current : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 1000000000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent 1) ” &&
  “ (RadixPassState input current 1) ”
  &&  (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  TT && emp 
|--
  “ (RadixPassState input input 1) ” &&
  “ (DecimalExponent 1) ” &&
  “ (PrefixMaximum input n max_value) ”
  &&  emp
)

noncomputable def sort_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  (RadixPassState input input 1)

noncomputable def sort_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  (DecimalExponent 1)

noncomputable def sort_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  (PrefixMaximum input n max_value)

noncomputable def sort_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
|--
  EX current_2 : (List Int), EX zero_prefix : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ”
  &&  (intArray.full a n current_2)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) (0 : Int) zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) (0 : Int) 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (exponent <= 100000000) ”
  &&  emp
)

noncomputable def sort_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def sort_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) > (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  (exponent <= 100000000)

noncomputable def sort_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (intArray.seg ( &( "count" ) ) (0 : Int) (digit + 1) (zero_prefix ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "count" ) ) (digit + 1) 10)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX zero_prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= (digit + 1)) ” &&
  “ ((digit + 1) <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ”
  &&  (intArray.full a n current_2)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) (digit + 1) zero_prefix_2)
  ** (intArray.undef_seg ( &( "count" ) ) (digit + 1) 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (zero_prefix ++ ((0 : Int) :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def sort_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (zero_prefix ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def sort_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) digit 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX counts : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) counts) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent (0 : Int) counts) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  TT && emp 
|--
  “ (DigitHistogramPrefix current exponent (0 : Int) zero_prefix) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) zero_prefix) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) zero_prefix) ”
  &&  emp
)

noncomputable def sort_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (DigitHistogramPrefix current exponent (0 : Int) zero_prefix)

noncomputable def sort_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) zero_prefix)

noncomputable def sort_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) zero_prefix)

noncomputable def sort_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX counts_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent i counts_2) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) = (Z.rem (Z.quot ((@Znth Int) (i) (current_2) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) < 10) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 counts_2)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  TT && emp 
|--
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) < 10) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) ”
  &&  emp
)

noncomputable def sort_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) < 10)

noncomputable def sort_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  ((0 : Int) <= (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10))

noncomputable def sort_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX counts_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) counts_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent (i + 1) counts_2) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 counts_2)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  TT && emp 
|--
  “ (DigitHistogramPrefix current exponent (i + 1) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts))) ”
  &&  emp
)

noncomputable def sort_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (DigitHistogramPrefix current exponent (i + 1) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))

noncomputable def sort_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))

noncomputable def sort_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (digit) (((Znth digit counts (0 : Int)) + 1)) (counts)))

noncomputable def sort_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX histogram : (List Int), EX totals : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent n histogram) ” &&
  “ (DigitPrefixTotals histogram totals 1) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  TT && emp 
|--
  EX histogram : (List Int),
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counts) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (DigitPrefixTotals histogram counts 1) ”
  &&  emp
)

noncomputable def sort_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals)))
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX histogram_2 : (List Int), EX totals_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ (1 <= (digit + 1)) ” &&
  “ ((digit + 1) <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent n histogram_2) ” &&
  “ (DigitPrefixTotals histogram_2 totals_2 (digit + 1)) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 totals_2)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  TT && emp 
|--
  EX histogram_2 : (List Int),
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ (1 <= (digit + 1)) ” &&
  “ ((digit + 1) <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals))) ” &&
  “ (DigitHistogramPrefix current exponent n histogram_2) ” &&
  “ (DigitPrefixTotals histogram_2 ((@replace_Znth Int) (digit) (((Znth digit totals (0 : Int)) + (Znth (digit - 1) totals (0 : Int)))) (totals)) (digit + 1)) ”
  &&  emp
)

noncomputable def sort_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX current_2 : (List Int), EX histogram_2 : (List Int), EX counters : (List Int), EX mixed_output : (List (Option Int)),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current_2 exponent ((n - 1) + 1) histogram_2 counters mixed_output) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit >= 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.undef_full ( &( "output" ) ) 1000)
|--
  EX histogram_2 : (List Int), EX mixed_output : (List (Option Int)),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current exponent ((n - 1) + 1) histogram_2 totals mixed_output) ”
  &&  (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
)

noncomputable def sort_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  EX current_2 : (List Int), EX histogram_2 : (List Int), EX counters_2 : (List Int), EX mixed_output_2 : (List (Option Int)),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current_2 exponent (i + 1) histogram_2 counters_2 mixed_output_2) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) = (Z.rem (Z.quot ((@Znth Int) (i) (current_2) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) < 10) ” &&
  “ (1 <= ((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int))) <= n) ”
  &&  (intArray.full a n current_2)
  ** (((( &( "count" ) ) + ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) * sizeof(INT)))) # Int |-> (((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int)))))
  ** (intArray.missing_i ( &( "count" ) ) (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) (0 : Int) 10 counters_2)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full ( &( "count" ) ) 10 counters)
|--
  EX histogram_2 : (List Int), EX counters_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current exponent (i + 1) histogram_2 counters_2 mixed_output) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) ” &&
  “ ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) < 10) ” &&
  “ (1 <= ((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int))) <= n) ”
  &&  (((( &( "count" ) ) + ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) * sizeof(INT)))) # Int |-> (((@Znth Int) ((Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10)) (counters_2) ((0 : Int)))))
  ** (intArray.missing_i ( &( "count" ) ) (Z.rem (Z.quot (Znth i current (0 : Int)) exponent) 10) (0 : Int) 10 counters_2)
)

noncomputable def sort_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  (intArray.mixed_full ( &( "output" ) ) 1000 ((@replace_Znth (Option Int)) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (((@Option.some Int) ((Znth i current (0 : Int))))) (mixed_output)))
  ** (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (counters)))
  ** (intArray.full a n current)
|--
  EX current_2 : (List Int), EX histogram_2 : (List Int), EX counters_2 : (List Int), EX mixed_output_2 : (List (Option Int)),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (DigitHistogramPrefix current_2 exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current_2 exponent ((i - 1) + 1) histogram_2 counters_2 mixed_output_2) ”
  &&  (intArray.full a n current_2)
  ** (intArray.full ( &( "count" ) ) 10 counters_2)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  TT && emp 
|--
  EX histogram_2 : (List Int),
  “ (((@Zlength Int) (histogram_2)) = 10) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ((((@Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) (counters) ((0 : Int))) - 1)) (counters))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) ((@replace_Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ((((@Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) (counters) ((0 : Int))) - 1)) (counters))) ” &&
  “ (DigitHistogramPrefix current exponent n histogram_2) ” &&
  “ (BucketPlacementProgress current exponent ((i - 1) + 1) histogram_2 ((@replace_Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ((((@Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) (counters) ((0 : Int))) - 1)) (counters)) ((@replace_Znth (Option Int)) ((((@Znth Int) ((Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) (counters) ((0 : Int))) - 1)) (((@Option.some Int) ((Znth i current (0 : Int))))) (mixed_output))) ”
  &&  emp
)

noncomputable def sort_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  EX current_2 : (List Int), EX bucket_starts : (List Int), EX pass_output : (List Int), EX working : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (StableDigitPass current_2 pass_output exponent) ” &&
  “ (RadixCopyPrefix current_2 pass_output working (0 : Int)) ”
  &&  (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  EX current_2 : (List Int), EX pass_output : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (StableDigitPass current_2 pass_output exponent) ” &&
  “ (RadixCopyPrefix current_2 pass_output current (0 : Int)) ”
  &&  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
)

noncomputable def sort_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.full a n ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) pass_output (0 : Int))) (working)))
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  EX current_2 : (List Int), EX bucket_starts_2 : (List Int), EX pass_output_2 : (List Int), EX working_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current_2 exponent) ” &&
  “ (StableDigitPass current_2 pass_output_2 exponent) ” &&
  “ (RadixCopyPrefix current_2 pass_output_2 working_2 (i + 1)) ”
  &&  (intArray.full a n working_2)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts_2)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output_2)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  TT && emp 
|--
  “ (RadixCopyPrefix current pass_output ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) pass_output (0 : Int))) (working)) (i + 1)) ”
  &&  emp
)

noncomputable def sort_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (RadixCopyPrefix current pass_output ((@replace_Znth Int) (i) ((Znth (i - (0 : Int)) pass_output (0 : Int))) (working)) (i + 1))

noncomputable def sort_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  EX current_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= (exponent * 10)) ” &&
  “ ((exponent * 10) <= 1000000000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current_2) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent (exponent * 10)) ” &&
  “ (RadixPassState input current_2 (exponent * 10)) ”
  &&  (intArray.full a n current_2)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
  ** (intArray.undef_full ( &( "count" ) ) 10)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (RadixPassState input working (exponent * 10)) ” &&
  “ (DecimalExponent (exponent * 10)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) working) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) working) ”
  &&  (intArray.undef_full ( &( "output" ) ) 1000)
)

noncomputable def sort_entail_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (RadixPassState input working (exponent * 10)) ”

noncomputable def sort_entail_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (DecimalExponent (exponent * 10)) ”

noncomputable def sort_entail_wit_16_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) working) ”

noncomputable def sort_entail_wit_16_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) working) ”

noncomputable def sort_entail_wit_16_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (intArray.full a n input)
|--
  EX output : (List Int),
  “ (Permutation input output) ” &&
  “ (increasing output) ”
  &&  (intArray.full a n output)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  TT && emp 
|--
  “ (increasing input) ” &&
  “ (Permutation input input) ”
  &&  emp
)

noncomputable def sort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (increasing input)

noncomputable def sort_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n <= 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (Permutation input input)

noncomputable def sort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  (intArray.full a n current)
|--
  EX output : (List Int),
  “ (Permutation input output) ” &&
  “ (increasing output) ”
  &&  (intArray.full a n output)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  TT && emp 
|--
  “ (increasing current) ” &&
  “ (Permutation input current) ”
  &&  emp
)

noncomputable def sort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  (increasing current)

noncomputable def sort_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (max_value : Int) (exponent : Int) ,
forall (PreH1 : ((Z.quot max_value exponent) <= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 1000000000)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH10 : (PrefixMaximum input n max_value)) (PreH11 : (DecimalExponent exponent)) (PreH12 : (RadixPassState input current exponent)) ,
  (Permutation input current)

noncomputable def sort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n > 1)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) ,
  (intArray.full a n input)
|--
  “ (n > 1) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ”
  &&  (((a + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) input (0 : Int))))
  ** (intArray.missing_i a (0 : Int) (0 : Int) n input)

noncomputable def sort_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : ((0 : Int) <= max_value)) (PreH7 : (max_value <= 999999999)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH10 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ” &&
  “ (PrefixMaximum input i max_value) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)

noncomputable def sort_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (max_value : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) > max_value)) (PreH2 : (i < n)) (PreH3 : (2 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((0 : Int) <= max_value)) (PreH8 : (max_value <= 999999999)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input)) (PreH11 : (PrefixMaximum input i max_value)) ,
  (intArray.full a n input)
|--
  “ ((Znth i input (0 : Int)) > max_value) ” &&
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) input) ” &&
  “ (PrefixMaximum input i max_value) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)

noncomputable def sort_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (zero_prefix : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= digit)) (PreH10 : (digit <= 10)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) ,
  (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_seg ( &( "count" ) ) digit 10)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (digit < 10) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) zero_prefix) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ”
  &&  (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "count" ) ) (digit + 1) 10)
  ** (intArray.full a n current)
  ** (intArray.seg ( &( "count" ) ) (0 : Int) digit zero_prefix)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH15 : (PrefixMaximum input n max_value)) (PreH16 : (DecimalExponent exponent)) (PreH17 : (RadixPassState input current exponent)) (PreH18 : (DigitHistogramPrefix current exponent i counts)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent i counts) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i current (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent i counts) ” &&
  “ (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit < 10) ”
  &&  (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> ((Znth digit counts (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counts)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (counts : (List Int)) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= max_value)) (PreH4 : (max_value <= 999999999)) (PreH5 : (1 <= exponent)) (PreH6 : (exponent <= 100000000)) (PreH7 : ((0 : Int) < (Z.quot max_value exponent))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (i)) counts)) (PreH14 : (PrefixMaximum input n max_value)) (PreH15 : (DecimalExponent exponent)) (PreH16 : (RadixPassState input current exponent)) (PreH17 : (DigitHistogramPrefix current exponent i counts)) (PreH18 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH19 : ((0 : Int) <= digit)) (PreH20 : (digit < 10)) ,
  (intArray.full ( &( "count" ) ) 10 counts)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) counts) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent i counts) ” &&
  “ (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit < 10) ”
  &&  (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counts)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (digit < 10) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ (1 <= digit) ” &&
  “ (digit <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (DigitPrefixTotals histogram totals digit) ”
  &&  (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> ((Znth digit totals (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 totals)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (digit < 10) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ (1 <= digit) ” &&
  “ (digit <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (DigitPrefixTotals histogram totals digit) ”
  &&  (((( &( "count" ) ) + ((digit - 1) * sizeof(INT)))) # Int |-> ((Znth (digit - 1) totals (0 : Int))))
  ** (intArray.missing_i ( &( "count" ) ) (digit - 1) (0 : Int) 10 totals)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (totals : (List Int)) (max_value : Int) (exponent : Int) (digit : Int) ,
forall (PreH1 : (digit < 10)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : (1 <= digit)) (PreH11 : (digit <= 10)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) totals)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (DigitPrefixTotals histogram totals digit)) ,
  (intArray.full ( &( "count" ) ) 10 totals)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)
|--
  “ (digit < 10) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ (1 <= digit) ” &&
  “ (digit <= 10) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) totals) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) totals) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (DigitPrefixTotals histogram totals digit) ”
  &&  (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 totals)
  ** (intArray.full a n current)
  ** (intArray.undef_full ( &( "output" ) ) 1000)

noncomputable def sort_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (histogram)) = 10)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) < (Z.quot max_value exponent))) (PreH10 : ((-1) <= i)) (PreH11 : (i < n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH18 : (PrefixMaximum input n max_value)) (PreH19 : (DecimalExponent exponent)) (PreH20 : (RadixPassState input current exponent)) (PreH21 : (DigitHistogramPrefix current exponent n histogram)) (PreH22 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) ,
  (intArray.full a n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (i >= (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i current (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n current)
  ** (intArray.full ( &( "count" ) ) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)

noncomputable def sort_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  (intArray.full a n current)
  ** (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output) ” &&
  “ (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit < 10) ” &&
  “ (1 <= ((@Znth Int) (digit) (counters) ((0 : Int)))) ” &&
  “ (((@Znth Int) (digit) (counters) ((0 : Int))) <= n) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i current (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n current)
  ** (((( &( "count" ) ) + (digit * sizeof(INT)))) # Int |-> ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)))
  ** (intArray.missing_i ( &( "count" ) ) digit (0 : Int) 10 counters)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)

noncomputable def sort_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (histogram : (List Int)) (counters : (List Int)) (mixed_output : (List (Option Int))) (max_value : Int) (exponent : Int) (i : Int) (digit : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (histogram)) = 10)) (PreH4 : ((0 : Int) <= max_value)) (PreH5 : (max_value <= 999999999)) (PreH6 : (1 <= exponent)) (PreH7 : (exponent <= 100000000)) (PreH8 : ((0 : Int) < (Z.quot max_value exponent))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (n)) counters)) (PreH17 : (PrefixMaximum input n max_value)) (PreH18 : (DecimalExponent exponent)) (PreH19 : (RadixPassState input current exponent)) (PreH20 : (DigitHistogramPrefix current exponent n histogram)) (PreH21 : (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output)) (PreH22 : (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10))) (PreH23 : ((0 : Int) <= digit)) (PreH24 : (digit < 10)) (PreH25 : (1 <= ((@Znth Int) (digit) (counters) ((0 : Int))))) (PreH26 : (((@Znth Int) (digit) (counters) ((0 : Int))) <= n)) ,
  (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (counters)))
  ** (intArray.full a n current)
  ** (intArray.mixed_full ( &( "output" ) ) 1000 mixed_output)
|--
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (histogram)) = 10) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) < (Z.quot max_value exponent)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) histogram) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) histogram) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counters) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (n)) counters) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (DigitHistogramPrefix current exponent n histogram) ” &&
  “ (BucketPlacementProgress current exponent (i + 1) histogram counters mixed_output) ” &&
  “ (digit = (Z.rem (Z.quot ((@Znth Int) (i) (current) ((0 : Int))) exponent) 10)) ” &&
  “ ((0 : Int) <= digit) ” &&
  “ (digit < 10) ” &&
  “ (1 <= ((@Znth Int) (digit) (counters) ((0 : Int)))) ” &&
  “ (((@Znth Int) (digit) (counters) ((0 : Int))) <= n) ”
  &&  (((( &( "output" ) ) + ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "output" ) ) (((@Znth Int) (digit) (counters) ((0 : Int))) - 1) (0 : Int) 1000 mixed_output)
  ** (intArray.full ( &( "count" ) ) 10 ((@replace_Znth Int) (digit) ((((@Znth Int) (digit) (counters) ((0 : Int))) - 1)) (counters)))
  ** (intArray.full a n current)

noncomputable def sort_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (StableDigitPass current pass_output exponent) ” &&
  “ (RadixCopyPrefix current pass_output working i) ”
  &&  (((( &( "output" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) pass_output (0 : Int))))
  ** (intArray.missing_i ( &( "output" ) ) i (0 : Int) n pass_output)
  ** (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)

noncomputable def sort_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (bucket_starts : (List Int)) (pass_output : (List Int)) (working : (List Int)) (max_value : Int) (exponent : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (current)) = n)) (PreH5 : ((0 : Int) <= max_value)) (PreH6 : (max_value <= 999999999)) (PreH7 : (1 <= exponent)) (PreH8 : (exponent <= 100000000)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output)) (PreH13 : (PrefixMaximum input n max_value)) (PreH14 : (DecimalExponent exponent)) (PreH15 : (RadixPassState input current exponent)) (PreH16 : (StableDigitPass current pass_output exponent)) (PreH17 : (RadixCopyPrefix current pass_output working i)) ,
  (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.full a n working)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ ((0 : Int) <= max_value) ” &&
  “ (max_value <= 999999999) ” &&
  “ (1 <= exponent) ” &&
  “ (exponent <= 100000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) pass_output) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (999999999)) pass_output) ” &&
  “ (PrefixMaximum input n max_value) ” &&
  “ (DecimalExponent exponent) ” &&
  “ (RadixPassState input current exponent) ” &&
  “ (StableDigitPass current pass_output exponent) ” &&
  “ (RadixCopyPrefix current pass_output working i) ”
  &&  (((a + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a i (0 : Int) n working)
  ** (intArray.seg ( &( "output" ) ) (0 : Int) n pass_output)
  ** (intArray.full ( &( "count" ) ) 10 bucket_starts)
  ** (intArray.undef_seg ( &( "output" ) ) n 1000)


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
  proof_of_sort_safety_wit_13 : sort_safety_wit_13 (programVariables := programVariables)
  proof_of_sort_safety_wit_14 : sort_safety_wit_14 (programVariables := programVariables)
  proof_of_sort_safety_wit_15 : sort_safety_wit_15 (programVariables := programVariables)
  proof_of_sort_safety_wit_16 : sort_safety_wit_16 (programVariables := programVariables)
  proof_of_sort_safety_wit_17 : sort_safety_wit_17 (programVariables := programVariables)
  proof_of_sort_safety_wit_18 : sort_safety_wit_18 (programVariables := programVariables)
  proof_of_sort_safety_wit_19 : sort_safety_wit_19 (programVariables := programVariables)
  proof_of_sort_safety_wit_21 : sort_safety_wit_21 (programVariables := programVariables)
  proof_of_sort_safety_wit_22 : sort_safety_wit_22 (programVariables := programVariables)
  proof_of_sort_safety_wit_23 : sort_safety_wit_23 (programVariables := programVariables)
  proof_of_sort_safety_wit_24 : sort_safety_wit_24 (programVariables := programVariables)
  proof_of_sort_safety_wit_25 : sort_safety_wit_25 (programVariables := programVariables)
  proof_of_sort_safety_wit_27 : sort_safety_wit_27 (programVariables := programVariables)
  proof_of_sort_safety_wit_28 : sort_safety_wit_28 (programVariables := programVariables)
  proof_of_sort_safety_wit_29 : sort_safety_wit_29 (programVariables := programVariables)
  proof_of_sort_safety_wit_30 : sort_safety_wit_30 (programVariables := programVariables)
  proof_of_sort_safety_wit_31 : sort_safety_wit_31 (programVariables := programVariables)
  proof_of_sort_safety_wit_32 : sort_safety_wit_32 (programVariables := programVariables)
  proof_of_sort_safety_wit_33 : sort_safety_wit_33 (programVariables := programVariables)
  proof_of_sort_safety_wit_34 : sort_safety_wit_34 (programVariables := programVariables)
  proof_of_sort_safety_wit_35 : sort_safety_wit_35 (programVariables := programVariables)
  proof_of_sort_safety_wit_36 : sort_safety_wit_36 (programVariables := programVariables)
  proof_of_sort_safety_wit_37 : sort_safety_wit_37 (programVariables := programVariables)
  proof_of_sort_safety_wit_38 : sort_safety_wit_38 (programVariables := programVariables)
  proof_of_sort_safety_wit_39 : sort_safety_wit_39 (programVariables := programVariables)
  proof_of_sort_safety_wit_40 : sort_safety_wit_40 (programVariables := programVariables)
  proof_of_sort_safety_wit_41 : sort_safety_wit_41 (programVariables := programVariables)
  proof_of_sort_safety_wit_42 : sort_safety_wit_42 (programVariables := programVariables)
  proof_of_sort_safety_wit_43 : sort_safety_wit_43 (programVariables := programVariables)
  proof_of_sort_safety_wit_44 : sort_safety_wit_44 (programVariables := programVariables)
  proof_of_sort_safety_wit_45 : sort_safety_wit_45 (programVariables := programVariables)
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
  proof_of_sort_partial_solve_wit_15 : sort_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_sort_safety_wit_20 : sort_safety_wit_20 (programVariables := programVariables)
  proof_of_sort_safety_wit_26 : sort_safety_wit_26 (programVariables := programVariables)
  proof_of_sort_entail_wit_1 : sort_entail_wit_1 (programVariables := programVariables)
  proof_of_sort_entail_wit_2_1 : sort_entail_wit_2_1 (programVariables := programVariables)
  proof_of_sort_entail_wit_2_2 : sort_entail_wit_2_2 (programVariables := programVariables)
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
  proof_of_sort_entail_wit_15 : sort_entail_wit_15 (programVariables := programVariables)
  proof_of_sort_entail_wit_16 : sort_entail_wit_16 (programVariables := programVariables)
  proof_of_sort_return_wit_1 : sort_return_wit_1 (programVariables := programVariables)
  proof_of_sort_return_wit_2 : sort_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.bucket_sort.bucket_sort_goal
