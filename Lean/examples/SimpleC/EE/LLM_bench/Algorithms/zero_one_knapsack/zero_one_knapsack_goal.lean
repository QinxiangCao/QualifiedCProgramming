import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program
import SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program
open SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance zero_one_knapsack_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def zeroOneKnapsack_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 300)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) ,
  ((( &( "width" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 90601)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
|--
  “ ((capacity + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (capacity + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 300)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) ,
  ((( &( "width" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 90601)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 300)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "width" ) )) # Int |-> ((capacity + 1)))
  ** (intArray.undef_full ( &( "dp" ) ) 90601)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i * width) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i * width) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * width) + j)) ”

noncomputable def zeroOneKnapsack_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((i * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * width)) ”

noncomputable def zeroOneKnapsack_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((i * width) + j))) (PreH2 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (width <= INT_MAX)) (PreH6 : (capacity <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (width >= INT_MIN)) (PreH11 : (capacity >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 300)) (PreH17 : ((0 : Int) <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= (capacity + 1))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i ≠ (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def zeroOneKnapsack_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "item" ) )) # Int |->_)
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "item" ) )) # Int |->_)
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH2 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH3 : (((i * width) + j) <= INT_MAX)) (PreH4 : ((i - 1) <= INT_MAX)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH7 : (((i * width) + j) >= INT_MIN)) (PreH8 : ((i - 1) >= INT_MIN)) (PreH9 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH10 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH11 : (j ≠ (0 : Int))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1))) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 300)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= (capacity + 1))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "without" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((((i - 1) * width) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + j)) ”

noncomputable def zeroOneKnapsack_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH2 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH3 : (((i * width) + j) <= INT_MAX)) (PreH4 : ((i - 1) <= INT_MAX)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH7 : (((i * width) + j) >= INT_MIN)) (PreH8 : ((i - 1) >= INT_MIN)) (PreH9 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH10 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH11 : (j ≠ (0 : Int))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1))) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 300)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= (capacity + 1))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "without" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def zeroOneKnapsack_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH2 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH3 : (((i * width) + j) <= INT_MAX)) (PreH4 : ((i - 1) <= INT_MAX)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH7 : (((i * width) + j) >= INT_MIN)) (PreH8 : ((i - 1) >= INT_MIN)) (PreH9 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH10 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH11 : (j ≠ (0 : Int))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1))) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 300)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= (capacity + 1))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "without" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH2 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH3 : (((i * width) + j) <= INT_MAX)) (PreH4 : ((i - 1) <= INT_MAX)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH7 : (((i * width) + j) >= INT_MIN)) (PreH8 : ((i - 1) >= INT_MIN)) (PreH9 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH10 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH11 : (j ≠ (0 : Int))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1))) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 300)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= (capacity + 1))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "without" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int))))) ”

noncomputable def zeroOneKnapsack_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j - (Znth (i - 1) weights_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - (Znth (i - 1) weights_l (0 : Int)))) ”

noncomputable def zeroOneKnapsack_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((i - 1) * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * width)) ”

noncomputable def zeroOneKnapsack_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "prev" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "with_val" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "prev" ) )) # Int |-> ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int)))) ”
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "with_val" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "prev" ) )) # Int |-> ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int)))) ”
)

noncomputable def zeroOneKnapsack_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "with_val" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "prev" ) )) # Int |-> ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= INT_MAX) ”

noncomputable def zeroOneKnapsack_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "with_val" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "prev" ) )) # Int |-> ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int)))) ”

noncomputable def zeroOneKnapsack_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) > j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) > j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def zeroOneKnapsack_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def zeroOneKnapsack_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((n * width) + capacity) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((n * width) + capacity)) ”

noncomputable def zeroOneKnapsack_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((n * width) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * width)) ”

noncomputable def zeroOneKnapsack_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 300)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 90601)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
|--
  EX dp_l : (List Int),
  “ ((capacity + 1) = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowsDone weights_l values_l capacity dp_l (0 : Int)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((0 : Int) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((0 : Int) * (capacity + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 300)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 300)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) ,
  (intArray.undef_full ( &( "dp" ) ) 90601)
|--
  EX dp_l : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowsDone weights_l values_l capacity dp_l (0 : Int)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((0 : Int) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((0 : Int) * (capacity + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
)

noncomputable def zeroOneKnapsack_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i * width) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i * width) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (0 : Int)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (0 : Int)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (0 : Int)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i * width) dp_l)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (0 : Int)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (0 : Int)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (width <= INT_MAX)) (PreH4 : (capacity <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((i * width) + j) <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (width >= INT_MIN)) (PreH10 : (capacity >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 300)) (PreH17 : ((0 : Int) <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= (capacity + 1))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  TT && emp 
|--
  “ (((i * (capacity + 1)) + j) < ((n + 1) * (capacity + 1))) ”
  &&  emp
)

noncomputable def zeroOneKnapsack_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (width <= INT_MAX)) (PreH4 : (capacity <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((i * width) + j) <= INT_MAX)) (PreH7 : (j >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (width >= INT_MIN)) (PreH10 : (capacity >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : (j <= capacity)) (PreH14 : (width = (capacity + 1))) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 300)) (PreH17 : ((0 : Int) <= capacity)) (PreH18 : (capacity <= 300)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= (capacity + 1))) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH25 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH28 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (((i * (capacity + 1)) + j) < ((n + 1) * (capacity + 1)))

noncomputable def zeroOneKnapsack_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((i * width) + j) <= INT_MAX)) (PreH2 : ((i - 1) <= INT_MAX)) (PreH3 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH5 : (((i * width) + j) >= INT_MIN)) (PreH6 : ((i - 1) >= INT_MIN)) (PreH7 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH8 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH9 : (j ≠ (0 : Int))) (PreH10 : (i ≠ (0 : Int))) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (width <= INT_MAX)) (PreH16 : (capacity <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (j >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (width >= INT_MIN)) (PreH21 : (capacity >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (j <= capacity)) (PreH24 : (width = (capacity + 1))) (PreH25 : ((0 : Int) <= n)) (PreH26 : (n <= 300)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : (capacity <= 300)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= (capacity + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH38 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  TT && emp 
|--
  “ ((((i - 1) * (capacity + 1)) + j) < ((i * (capacity + 1)) + j)) ”
  &&  emp
)

noncomputable def zeroOneKnapsack_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((i * width) + j) <= INT_MAX)) (PreH2 : ((i - 1) <= INT_MAX)) (PreH3 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH5 : (((i * width) + j) >= INT_MIN)) (PreH6 : ((i - 1) >= INT_MIN)) (PreH7 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH8 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH9 : (j ≠ (0 : Int))) (PreH10 : (i ≠ (0 : Int))) (PreH11 : ((0 : Int) <= ((i * width) + j))) (PreH12 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH13 : (j <= INT_MAX)) (PreH14 : (i <= INT_MAX)) (PreH15 : (width <= INT_MAX)) (PreH16 : (capacity <= INT_MAX)) (PreH17 : (n <= INT_MAX)) (PreH18 : (j >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (width >= INT_MIN)) (PreH21 : (capacity >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (j <= capacity)) (PreH24 : (width = (capacity + 1))) (PreH25 : ((0 : Int) <= n)) (PreH26 : (n <= 300)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : (capacity <= 300)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : ((0 : Int) <= j)) (PreH32 : (j <= (capacity + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH38 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((((i - 1) * (capacity + 1)) + j) < ((i * (capacity + 1)) + j))

noncomputable def zeroOneKnapsack_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int))))) ” &&
  “ ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j)) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= j) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "width" ) )) # Int |-> (width))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "w" ) )) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** ((( &( "without" ) )) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "item" ) )) # Int |-> ((i - 1)))
  ** ((( &( "idx" ) )) # Int |-> (((i * width) + j)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH3 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH4 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH5 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH6 : (((i * width) + j) <= INT_MAX)) (PreH7 : ((i - 1) <= INT_MAX)) (PreH8 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH10 : (((i * width) + j) >= INT_MIN)) (PreH11 : ((i - 1) >= INT_MIN)) (PreH12 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH13 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH14 : (j ≠ (0 : Int))) (PreH15 : (i ≠ (0 : Int))) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH18 : (j <= INT_MAX)) (PreH19 : (i <= INT_MAX)) (PreH20 : (width <= INT_MAX)) (PreH21 : (capacity <= INT_MAX)) (PreH22 : (n <= INT_MAX)) (PreH23 : (j >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (width >= INT_MIN)) (PreH26 : (capacity >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (j <= capacity)) (PreH29 : (width = (capacity + 1))) (PreH30 : ((0 : Int) <= n)) (PreH31 : (n <= 300)) (PreH32 : ((0 : Int) <= capacity)) (PreH33 : (capacity <= 300)) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i <= n)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= (capacity + 1))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH43 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  TT && emp 
|--
  “ ((((i - 1) * (capacity + 1)) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * (capacity + 1)) + j)) ”
  &&  emp
)

noncomputable def zeroOneKnapsack_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH3 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH4 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH5 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH6 : (((i * width) + j) <= INT_MAX)) (PreH7 : ((i - 1) <= INT_MAX)) (PreH8 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH9 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH10 : (((i * width) + j) >= INT_MIN)) (PreH11 : ((i - 1) >= INT_MIN)) (PreH12 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH13 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH14 : (j ≠ (0 : Int))) (PreH15 : (i ≠ (0 : Int))) (PreH16 : ((0 : Int) <= ((i * width) + j))) (PreH17 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH18 : (j <= INT_MAX)) (PreH19 : (i <= INT_MAX)) (PreH20 : (width <= INT_MAX)) (PreH21 : (capacity <= INT_MAX)) (PreH22 : (n <= INT_MAX)) (PreH23 : (j >= INT_MIN)) (PreH24 : (i >= INT_MIN)) (PreH25 : (width >= INT_MIN)) (PreH26 : (capacity >= INT_MIN)) (PreH27 : (n >= INT_MIN)) (PreH28 : (j <= capacity)) (PreH29 : (width = (capacity + 1))) (PreH30 : ((0 : Int) <= n)) (PreH31 : (n <= 300)) (PreH32 : ((0 : Int) <= capacity)) (PreH33 : (capacity <= 300)) (PreH34 : ((0 : Int) <= i)) (PreH35 : (i <= n)) (PreH36 : ((0 : Int) <= j)) (PreH37 : (j <= (capacity + 1))) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH43 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  ((((i - 1) * (capacity + 1)) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * (capacity + 1)) + j))

noncomputable def zeroOneKnapsack_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_6_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_6_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) > j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) > j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (((i * width) + j) + 1) (dp_l ++ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) :: (@List.nil Int))))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + (j + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1)) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i + 1) * width) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i + 1) * width) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= (capacity + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH16 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l_2) ” &&
  “ (KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i + 1) * width) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i + 1) * width) ((n + 1) * (capacity + 1)))
)

noncomputable def zeroOneKnapsack_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i * width) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i * width) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= ((n * width) + capacity)) ” &&
  “ (((n * width) + capacity) < ((n + 1) * (capacity + 1))) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (width = (capacity + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 300)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 300)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH14 : (KnapsackRowsDone weights_l values_l capacity dp_l i)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i * width) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i * width) ((n + 1) * (capacity + 1)))
|--
  EX dp_l_2 : (List Int),
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l_2 (0 : Int))) ” &&
  “ ((0 : Int) <= ((n * width) + capacity)) ” &&
  “ (((n * width) + capacity) < ((n + 1) * (capacity + 1))) ”
  &&  (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l_2)
)

noncomputable def zeroOneKnapsack_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** ((( &( "width" ) )) # Int |-> (width))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int))) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_full ( &( "dp" ) ) 90601)
  ** ((( &( "width" ) )) # Int |->_)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  (intArray.undef_full ( &( "dp" ) ) 90601)
)

noncomputable def zeroOneKnapsack_entail_wit_9_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  (intArray.undef_full ( &( "dp" ) ) 90601)

noncomputable def zeroOneKnapsack_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (result : Int) ,
forall (PreH1 : (KnapsackMaxValue weights_l values_l n capacity result)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
|--
  “ (KnapsackMaxValue weights_l values_l n capacity result) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)

noncomputable def zeroOneKnapsack_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i = (0 : Int))) (PreH2 : ((0 : Int) <= ((i * width) + j))) (PreH3 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH4 : (j <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (width <= INT_MAX)) (PreH7 : (capacity <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (j >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (width >= INT_MIN)) (PreH12 : (capacity >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (j <= capacity)) (PreH15 : (width = (capacity + 1))) (PreH16 : ((0 : Int) <= n)) (PreH17 : (n <= 300)) (PreH18 : ((0 : Int) <= capacity)) (PreH19 : (capacity <= 300)) (PreH20 : ((0 : Int) <= i)) (PreH21 : (i <= n)) (PreH22 : ((0 : Int) <= j)) (PreH23 : (j <= (capacity + 1))) (PreH24 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH27 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH28 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH29 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (i = (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j = (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (j = (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((weights + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) weights_l (0 : Int))))
  ** (intArray.missing_i weights (i - 1) (0 : Int) n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j ≠ (0 : Int))) (PreH2 : (i ≠ (0 : Int))) (PreH3 : ((0 : Int) <= ((i * width) + j))) (PreH4 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH5 : (j <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (width <= INT_MAX)) (PreH8 : (capacity <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (capacity >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= capacity)) (PreH16 : (width = (capacity + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 300)) (PreH19 : ((0 : Int) <= capacity)) (PreH20 : (capacity <= 300)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : ((0 : Int) <= j)) (PreH24 : (j <= (capacity + 1))) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH26 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH27 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH30 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((values + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) values_l (0 : Int))))
  ** (intArray.missing_i values (i - 1) (0 : Int) n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH2 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH3 : (((i * width) + j) <= INT_MAX)) (PreH4 : ((i - 1) <= INT_MAX)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH6 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH7 : (((i * width) + j) >= INT_MIN)) (PreH8 : ((i - 1) >= INT_MIN)) (PreH9 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH10 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH11 : (j ≠ (0 : Int))) (PreH12 : (i ≠ (0 : Int))) (PreH13 : ((0 : Int) <= ((i * width) + j))) (PreH14 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH15 : (j <= INT_MAX)) (PreH16 : (i <= INT_MAX)) (PreH17 : (width <= INT_MAX)) (PreH18 : (capacity <= INT_MAX)) (PreH19 : (n <= INT_MAX)) (PreH20 : (j >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (width >= INT_MIN)) (PreH23 : (capacity >= INT_MIN)) (PreH24 : (n >= INT_MIN)) (PreH25 : (j <= capacity)) (PreH26 : (width = (capacity + 1))) (PreH27 : ((0 : Int) <= n)) (PreH28 : (n <= 300)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : (capacity <= 300)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= n)) (PreH33 : ((0 : Int) <= j)) (PreH34 : (j <= (capacity + 1))) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH40 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + ((((i - 1) * width) + j) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) (((i - 1) * width) + j) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH2 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH3 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH5 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH6 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH7 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH8 : (((i * width) + j) <= INT_MAX)) (PreH9 : ((i - 1) <= INT_MAX)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH12 : (((i * width) + j) >= INT_MIN)) (PreH13 : ((i - 1) >= INT_MIN)) (PreH14 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH15 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH16 : (j ≠ (0 : Int))) (PreH17 : (i ≠ (0 : Int))) (PreH18 : ((0 : Int) <= ((i * width) + j))) (PreH19 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH20 : (j <= INT_MAX)) (PreH21 : (i <= INT_MAX)) (PreH22 : (width <= INT_MAX)) (PreH23 : (capacity <= INT_MAX)) (PreH24 : (n <= INT_MAX)) (PreH25 : (j >= INT_MIN)) (PreH26 : (i >= INT_MIN)) (PreH27 : (width >= INT_MIN)) (PreH28 : (capacity >= INT_MIN)) (PreH29 : (n >= INT_MIN)) (PreH30 : (j <= capacity)) (PreH31 : (width = (capacity + 1))) (PreH32 : ((0 : Int) <= n)) (PreH33 : (n <= 300)) (PreH34 : ((0 : Int) <= capacity)) (PreH35 : (capacity <= 300)) (PreH36 : ((0 : Int) <= i)) (PreH37 : (i <= n)) (PreH38 : ((0 : Int) <= j)) (PreH39 : (j <= (capacity + 1))) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH42 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH45 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int))))) ” &&
  “ ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j)) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= j) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) * sizeof(INT)))) # Int |-> ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) > (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int))))) ” &&
  “ ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j)) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= j) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)))) (PreH2 : ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))))) (PreH3 : ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j))) (PreH4 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX)) (PreH5 : ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= j)) (PreH7 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH8 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH9 : (((i * width) + j) <= INT_MAX)) (PreH10 : ((i - 1) <= INT_MAX)) (PreH11 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH12 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH13 : (((i * width) + j) >= INT_MIN)) (PreH14 : ((i - 1) >= INT_MIN)) (PreH15 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH16 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH17 : (j ≠ (0 : Int))) (PreH18 : (i ≠ (0 : Int))) (PreH19 : ((0 : Int) <= ((i * width) + j))) (PreH20 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH21 : (j <= INT_MAX)) (PreH22 : (i <= INT_MAX)) (PreH23 : (width <= INT_MAX)) (PreH24 : (capacity <= INT_MAX)) (PreH25 : (n <= INT_MAX)) (PreH26 : (j >= INT_MIN)) (PreH27 : (i >= INT_MIN)) (PreH28 : (width >= INT_MIN)) (PreH29 : (capacity >= INT_MIN)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= capacity)) (PreH32 : (width = (capacity + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 300)) (PreH35 : ((0 : Int) <= capacity)) (PreH36 : (capacity <= 300)) (PreH37 : ((0 : Int) <= i)) (PreH38 : (i <= n)) (PreH39 : ((0 : Int) <= j)) (PreH40 : (j <= (capacity + 1))) (PreH41 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH46 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) - (0 : Int)) dp_l (0 : Int)) + (Znth (i - 1) values_l (0 : Int))) <= (Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int))) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int))))) ” &&
  “ ((((i - 1) * width) + (j - (Znth (i - 1) weights_l (0 : Int)))) < ((i * width) + j)) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth ((((i - 1) * width) + j) - (0 : Int)) dp_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= j) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) weights_l (0 : Int)) > j)) (PreH2 : ((0 : Int) <= (((i - 1) * width) + j))) (PreH3 : ((((i - 1) * width) + j) < ((i * width) + j))) (PreH4 : (((i * width) + j) <= INT_MAX)) (PreH5 : ((i - 1) <= INT_MAX)) (PreH6 : ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX)) (PreH7 : ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX)) (PreH8 : (((i * width) + j) >= INT_MIN)) (PreH9 : ((i - 1) >= INT_MIN)) (PreH10 : ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN)) (PreH11 : ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN)) (PreH12 : (j ≠ (0 : Int))) (PreH13 : (i ≠ (0 : Int))) (PreH14 : ((0 : Int) <= ((i * width) + j))) (PreH15 : (((i * width) + j) < ((n + 1) * (capacity + 1)))) (PreH16 : (j <= INT_MAX)) (PreH17 : (i <= INT_MAX)) (PreH18 : (width <= INT_MAX)) (PreH19 : (capacity <= INT_MAX)) (PreH20 : (n <= INT_MAX)) (PreH21 : (j >= INT_MIN)) (PreH22 : (i >= INT_MIN)) (PreH23 : (width >= INT_MIN)) (PreH24 : (capacity >= INT_MIN)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= capacity)) (PreH27 : (width = (capacity + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 300)) (PreH30 : ((0 : Int) <= capacity)) (PreH31 : (capacity <= 300)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i <= n)) (PreH34 : ((0 : Int) <= j)) (PreH35 : (j <= (capacity + 1))) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l)) (PreH41 : (KnapsackRowProgress weights_l values_l capacity dp_l i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ ((Znth (i - 1) weights_l (0 : Int)) > j) ” &&
  “ ((0 : Int) <= (((i - 1) * width) + j)) ” &&
  “ ((((i - 1) * width) + j) < ((i * width) + j)) ” &&
  “ (((i * width) + j) <= INT_MAX) ” &&
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) <= INT_MAX) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) <= INT_MAX) ” &&
  “ (((i * width) + j) >= INT_MIN) ” &&
  “ ((i - 1) >= INT_MIN) ” &&
  “ ((Znth (i - 1) weights_l (0 : Int)) >= INT_MIN) ” &&
  “ ((Znth (i - 1) values_l (0 : Int)) >= INT_MIN) ” &&
  “ (j ≠ (0 : Int)) ” &&
  “ (i ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= ((i * width) + j)) ” &&
  “ (((i * width) + j) < ((n + 1) * (capacity + 1))) ” &&
  “ (j <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (width <= INT_MAX) ” &&
  “ (capacity <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (width >= INT_MIN) ” &&
  “ (capacity >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= capacity) ” &&
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (4000000)) dp_l) ” &&
  “ (KnapsackRowProgress weights_l values_l capacity dp_l i j) ”
  &&  (((( &( "dp" ) ) + (((i * width) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) ((i * width) + j) dp_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)

noncomputable def zeroOneKnapsack_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (weights : Int) (values : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (width : Int) ,
forall (PreH1 : (width = (capacity + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 300)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 300)) (PreH6 : (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int)))) (PreH7 : ((0 : Int) <= ((n * width) + capacity))) (PreH8 : (((n * width) + capacity) < ((n + 1) * (capacity + 1)))) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full ( &( "dp" ) ) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)
|--
  “ (width = (capacity + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 300) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 300) ” &&
  “ (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l (0 : Int))) ” &&
  “ ((0 : Int) <= ((n * width) + capacity)) ” &&
  “ (((n * width) + capacity) < ((n + 1) * (capacity + 1))) ”
  &&  (((( &( "dp" ) ) + (((n * width) + capacity) * sizeof(INT)))) # Int |-> ((Znth ((n * width) + capacity) dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) ((n * width) + capacity) (0 : Int) ((n + 1) * (capacity + 1)) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.undef_seg ( &( "dp" ) ) ((n + 1) * (capacity + 1)) 90601)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_zeroOneKnapsack_safety_wit_1 : zeroOneKnapsack_safety_wit_1 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_2 : zeroOneKnapsack_safety_wit_2 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_3 : zeroOneKnapsack_safety_wit_3 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_4 : zeroOneKnapsack_safety_wit_4 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_5 : zeroOneKnapsack_safety_wit_5 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_6 : zeroOneKnapsack_safety_wit_6 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_7 : zeroOneKnapsack_safety_wit_7 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_8 : zeroOneKnapsack_safety_wit_8 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_9 : zeroOneKnapsack_safety_wit_9 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_10 : zeroOneKnapsack_safety_wit_10 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_11 : zeroOneKnapsack_safety_wit_11 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_12 : zeroOneKnapsack_safety_wit_12 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_13 : zeroOneKnapsack_safety_wit_13 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_14 : zeroOneKnapsack_safety_wit_14 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_15 : zeroOneKnapsack_safety_wit_15 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_16 : zeroOneKnapsack_safety_wit_16 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_17 : zeroOneKnapsack_safety_wit_17 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_18 : zeroOneKnapsack_safety_wit_18 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_19 : zeroOneKnapsack_safety_wit_19 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_20 : zeroOneKnapsack_safety_wit_20 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_21 : zeroOneKnapsack_safety_wit_21 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_23 : zeroOneKnapsack_safety_wit_23 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_24 : zeroOneKnapsack_safety_wit_24 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_25 : zeroOneKnapsack_safety_wit_25 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_26 : zeroOneKnapsack_safety_wit_26 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_27 : zeroOneKnapsack_safety_wit_27 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_28 : zeroOneKnapsack_safety_wit_28 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_29 : zeroOneKnapsack_safety_wit_29 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_30 : zeroOneKnapsack_safety_wit_30 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_31 : zeroOneKnapsack_safety_wit_31 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_32 : zeroOneKnapsack_safety_wit_32 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_33 : zeroOneKnapsack_safety_wit_33 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_34 : zeroOneKnapsack_safety_wit_34 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_35 : zeroOneKnapsack_safety_wit_35 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_36 : zeroOneKnapsack_safety_wit_36 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_return_wit_1 : zeroOneKnapsack_return_wit_1 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_1 : zeroOneKnapsack_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_2 : zeroOneKnapsack_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_3 : zeroOneKnapsack_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_4 : zeroOneKnapsack_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_5 : zeroOneKnapsack_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_6 : zeroOneKnapsack_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_7 : zeroOneKnapsack_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_8 : zeroOneKnapsack_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_9 : zeroOneKnapsack_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_partial_solve_wit_10 : zeroOneKnapsack_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_safety_wit_22 : zeroOneKnapsack_safety_wit_22 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_1 : zeroOneKnapsack_entail_wit_1 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_2 : zeroOneKnapsack_entail_wit_2 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_3 : zeroOneKnapsack_entail_wit_3 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_4 : zeroOneKnapsack_entail_wit_4 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_5 : zeroOneKnapsack_entail_wit_5 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_6_1 : zeroOneKnapsack_entail_wit_6_1 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_6_2 : zeroOneKnapsack_entail_wit_6_2 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_6_3 : zeroOneKnapsack_entail_wit_6_3 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_6_4 : zeroOneKnapsack_entail_wit_6_4 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_6_5 : zeroOneKnapsack_entail_wit_6_5 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_7 : zeroOneKnapsack_entail_wit_7 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_8 : zeroOneKnapsack_entail_wit_8 (programVariables := programVariables)
  proof_of_zeroOneKnapsack_entail_wit_9 : zeroOneKnapsack_entail_wit_9 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.zero_one_knapsack.zero_one_knapsack_goal
