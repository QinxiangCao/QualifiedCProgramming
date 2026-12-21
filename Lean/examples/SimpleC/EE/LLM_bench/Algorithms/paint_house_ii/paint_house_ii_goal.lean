import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program
import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program
open SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance paint_house_ii_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def paint_house_ii_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  ((( &( "min1" ) )) # Int |->_)
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def paint_house_ii_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  ((( &( "min2" ) )) # Int |->_)
  ** ((( &( "min1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def paint_house_ii_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  ((( &( "min1_color" ) )) # Int |->_)
  ** ((( &( "min2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "min1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def paint_house_ii_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  ((( &( "min1_color" ) )) # Int |->_)
  ** ((( &( "min2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "min1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def paint_house_ii_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "min1_color" ) )) # Int |-> ((-1)))
  ** ((( &( "min2" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "min1" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def paint_house_ii_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  ((( &( "new_min1" ) )) # Int |->_)
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def paint_house_ii_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  ((( &( "new_min2" ) )) # Int |->_)
  ** ((( &( "new_min1" ) )) # Int |-> (1000000000))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def paint_house_ii_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  ((( &( "new_min1_color" ) )) # Int |->_)
  ** ((( &( "new_min2" ) )) # Int |-> (1000000000))
  ** ((( &( "new_min1" ) )) # Int |-> (1000000000))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def paint_house_ii_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  ((( &( "new_min1_color" ) )) # Int |->_)
  ** ((( &( "new_min2" ) )) # Int |-> (1000000000))
  ** ((( &( "new_min1" ) )) # Int |-> (1000000000))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def paint_house_ii_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "new_min1_color" ) )) # Int |-> ((-1)))
  ** ((( &( "new_min2" ) )) # Int |-> (1000000000))
  ** ((( &( "new_min1" ) )) # Int |-> (1000000000))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** (intPtrArray2.full costs n costs_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def paint_house_ii_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH18 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH19 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < n)) (PreH26 : ((0 : Int) <= c)) (PreH27 : (c <= k)) (PreH28 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** ((( &( "total" ) )) # Int |->_)
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "prev" ) )) # Int |-> (prev))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "new_min1_color" ) )) # Int |-> (new_min1_color))
  ** ((( &( "new_min2" ) )) # Int |-> (new_min2))
  ** ((( &( "new_min1" ) )) # Int |-> (new_min1))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ”

noncomputable def paint_house_ii_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "new_min1_color" ) )) # Int |-> (new_min1_color))
  ** ((( &( "new_min1" ) )) # Int |-> (new_min1))
  ** ((( &( "new_min2" ) )) # Int |-> (new_min2))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def paint_house_ii_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "min1_color" ) )) # Int |-> (min1_color))
  ** ((( &( "min2" ) )) # Int |-> (min2))
  ** ((( &( "min1" ) )) # Int |-> (min1))
  ** ((( &( "new_min1_color" ) )) # Int |-> (new_min1_color))
  ** ((( &( "new_min1" ) )) # Int |-> (new_min1))
  ** ((( &( "new_min2" ) )) # Int |-> (new_min2))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def paint_house_ii_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (new_min1_color))
  ** ((( &( "min1" ) )) # Int |-> (new_min1))
  ** ((( &( "min2" ) )) # Int |-> (new_min2))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def paint_house_ii_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "min1_color" ) )) # Int |-> (new_min1_color))
  ** ((( &( "min1" ) )) # Int |-> (new_min1))
  ** ((( &( "min2" ) )) # Int |-> (new_min2))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def paint_house_ii_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  (intPtrArray2.full costs n costs_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k (0 : Int) (0 : Int) (0 : Int) (-1)) ”
  &&  (intPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  TT && emp 
|--
  “ (PaintHouseIIRowMinima costs_l n k (0 : Int) (0 : Int) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) ,
  (PaintHouseIIRowMinima costs_l n k (0 : Int) (0 : Int) (0 : Int) (-1))

noncomputable def paint_house_ii_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (intPtrArray2.full costs n costs_l)
|--
  EX row_ptr : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((-1) <= min1_color) ” &&
  “ (min1_color < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < k) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (0 : Int) min1 min2 min1_color 1000000000 1000000000 (-1)) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (0 : Int) min1 min2 min1_color 1000000000 1000000000 (-1)) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (PaintHouseIIColorMinima costs_l n k i (0 : Int) min1 min2 min1_color 1000000000 1000000000 (-1))

noncomputable def paint_house_ii_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (((@Zlength Int) ((Znth i costs_l __default))) = k)

noncomputable def paint_house_ii_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((min2 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 c c min2) ” &&
  “ ((min2 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (PaintHouseIIPrevSelection min1 min2 c c min2)

noncomputable def paint_house_ii_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((min2 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)

noncomputable def paint_house_ii_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)

noncomputable def paint_house_ii_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c = min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))

noncomputable def paint_house_ii_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((min1 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c min1) ” &&
  “ ((min1 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (PaintHouseIIPrevSelection min1 min2 min1_color c min1)

noncomputable def paint_house_ii_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((min1 + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)

noncomputable def paint_house_ii_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)

noncomputable def paint_house_ii_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c ≠ min1_color)) (PreH2 : (c < k)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c <= k)) (PreH17 : ((-1) <= min1_color)) (PreH18 : (min1_color < k)) (PreH19 : ((0 : Int) <= min1)) (PreH20 : (min1 <= 1000000000)) (PreH21 : ((0 : Int) <= min2)) (PreH22 : (min2 <= 1000000000)) (PreH23 : ((-1) <= new_min1_color)) (PreH24 : (new_min1_color < k)) (PreH25 : ((0 : Int) <= new_min1)) (PreH26 : (new_min1 <= 1000000000)) (PreH27 : ((0 : Int) <= new_min2)) (PreH28 : (new_min2 <= 1000000000)) (PreH29 : ((0 : Int) <= i)) (PreH30 : (i <= n)) (PreH31 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH32 : ((0 : Int) <= i)) (PreH33 : (i < n)) (PreH34 : ((0 : Int) <= c)) (PreH35 : (c <= k)) (PreH36 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))

noncomputable def paint_house_ii_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1 c) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1 c) ” &&
  “ (new_min1 <= 1000000000) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1 c)

noncomputable def paint_house_ii_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c < k)) (PreH16 : ((0 : Int) <= prev)) (PreH17 : (prev <= 1000000000)) (PreH18 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH19 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH20 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH21 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH22 : ((0 : Int) <= i)) (PreH23 : (i <= n)) (PreH24 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH25 : ((0 : Int) <= i)) (PreH26 : (i < n)) (PreH27 : ((0 : Int) <= c)) (PreH28 : (c <= k)) (PreH29 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (new_min1 <= 1000000000)

noncomputable def paint_house_ii_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1_color) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1_color) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1_color < k) ” &&
  “ ((-1) <= new_min1_color) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 (prev + (Znth c (Znth i costs_l __default) (0 : Int))) new_min1_color)

noncomputable def paint_house_ii_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= new_min1)

noncomputable def paint_house_ii_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (new_min1_color < k)

noncomputable def paint_house_ii_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) < new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((-1) <= new_min1_color)

noncomputable def paint_house_ii_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) = (prev + (Znth c (Znth i costs_l __default) (0 : Int)))) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1_color < k) ” &&
  “ ((-1) <= new_min1_color) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)

noncomputable def paint_house_ii_entail_wit_4_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= new_min2)

noncomputable def paint_house_ii_entail_wit_4_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= new_min1)

noncomputable def paint_house_ii_entail_wit_4_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (new_min1_color < k)

noncomputable def paint_house_ii_entail_wit_4_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min2)) (PreH2 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) >= new_min1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 10000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 1000)) (PreH7 : ((n * k) <= 1000000)) (PreH8 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH11 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH12 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= c)) (PreH16 : (c < k)) (PreH17 : ((0 : Int) <= prev)) (PreH18 : (prev <= 1000000000)) (PreH19 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH20 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH21 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH22 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH23 : ((0 : Int) <= i)) (PreH24 : (i <= n)) (PreH25 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH26 : ((0 : Int) <= i)) (PreH27 : (i < n)) (PreH28 : ((0 : Int) <= c)) (PreH29 : (c <= k)) (PreH30 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((-1) <= new_min1_color)

noncomputable def paint_house_ii_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  EX row_ptr_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ ((-1) <= min1_color) ” &&
  “ (min1_color < k) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min2 <= 1000000000) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.missing_i costs n i row_ptr_2 costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr_2))
  ** (intArray.full row_ptr_2 ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  TT && emp 
|--
  “ (min2 <= 1000000000) ” &&
  “ ((0 : Int) <= min2) ” &&
  “ (min1 <= 1000000000) ” &&
  “ ((0 : Int) <= min1) ” &&
  “ (min1_color < k) ” &&
  “ ((-1) <= min1_color) ”
  &&  emp
)

noncomputable def paint_house_ii_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (min2 <= 1000000000)

noncomputable def paint_house_ii_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= min2)

noncomputable def paint_house_ii_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (min1 <= 1000000000)

noncomputable def paint_house_ii_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((0 : Int) <= min1)

noncomputable def paint_house_ii_entail_wit_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (min1_color < k)

noncomputable def paint_house_ii_entail_wit_5_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (c : Int) (prev : Int) (total : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= total)) (PreH18 : (total <= 1000000000)) (PreH19 : (total = (prev + (Znth c (Znth i costs_l __default) (0 : Int))))) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((-1) <= new_min1_color)) (PreH22 : (new_min1_color < k)) (PreH23 : ((0 : Int) <= new_min1)) (PreH24 : (new_min1 <= 1000000000)) (PreH25 : ((0 : Int) <= new_min2)) (PreH26 : (new_min2 <= 1000000000)) (PreH27 : ((0 : Int) <= i)) (PreH28 : (i <= n)) (PreH29 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < n)) (PreH32 : ((0 : Int) <= (c + 1))) (PreH33 : ((c + 1) <= k)) (PreH34 : (PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  ((-1) <= min1_color)

noncomputable def paint_house_ii_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-1) <= new_min1_color) ” &&
  “ (new_min1_color < k) ” &&
  “ ((0 : Int) <= new_min1) ” &&
  “ (new_min1 <= 1000000000) ” &&
  “ ((0 : Int) <= new_min2) ” &&
  “ (new_min2 <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k (i + 1) new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (PaintHouseIIRowMinima costs_l n k (i + 1) new_min1 new_min2 new_min1_color) ”
  &&  (intPtrArray2.full costs n costs_l)
)

noncomputable def paint_house_ii_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (PaintHouseIIRowMinima costs_l n k (i + 1) new_min1 new_min2 new_min1_color) ”

noncomputable def paint_house_ii_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (min1_color : Int) (min1 : Int) (min2 : Int) (new_min1_color : Int) (new_min1 : Int) (new_min2 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (c >= k)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((0 : Int) <= c)) (PreH15 : (c <= k)) (PreH16 : ((-1) <= min1_color)) (PreH17 : (min1_color < k)) (PreH18 : ((0 : Int) <= min1)) (PreH19 : (min1 <= 1000000000)) (PreH20 : ((0 : Int) <= min2)) (PreH21 : (min2 <= 1000000000)) (PreH22 : ((-1) <= new_min1_color)) (PreH23 : (new_min1_color < k)) (PreH24 : ((0 : Int) <= new_min1)) (PreH25 : (new_min1 <= 1000000000)) (PreH26 : ((0 : Int) <= new_min2)) (PreH27 : (new_min2 <= 1000000000)) (PreH28 : ((0 : Int) <= i)) (PreH29 : (i <= n)) (PreH30 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i < n)) (PreH33 : ((0 : Int) <= c)) (PreH34 : (c <= k)) (PreH35 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  (intPtrArray2.full costs n costs_l)

noncomputable def paint_house_ii_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (intPtrArray2.full costs n costs_l)
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1) ”
  &&  (intPtrArray2.full costs n costs_l)
) ∨
(
forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  TT && emp 
|--
  “ (PaintHouseIIOptimalCost costs_l n k min1) ”
  &&  emp
)

noncomputable def paint_house_ii_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (n : Int) (k : Int) (i : Int) (min1_color : Int) (min1 : Int) (min2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 10000)) (PreH4 : (2 <= k)) (PreH5 : (k <= 1000)) (PreH6 : ((n * k) <= 1000000)) (PreH7 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH8 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH10 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((-1) <= min1_color)) (PreH14 : (min1_color < k)) (PreH15 : ((0 : Int) <= min1)) (PreH16 : (min1 <= 1000000000)) (PreH17 : ((0 : Int) <= min2)) (PreH18 : (min2 <= 1000000000)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i <= n)) (PreH21 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) ,
  (PaintHouseIIOptimalCost costs_l n k min1)

noncomputable def paint_house_ii_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (costs_l : (List (List Int))) (costs : Int) (n : Int) (k : Int) (row_ptr : Int) (i : Int) (c : Int) (prev : Int) (min1_color : Int) (min2 : Int) (min1 : Int) (new_min1_color : Int) (new_min2 : Int) (new_min1 : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 10000)) (PreH3 : (2 <= k)) (PreH4 : (k <= 1000)) (PreH5 : ((n * k) <= 1000000)) (PreH6 : (((@Zlength (List Int)) (costs_l)) = n)) (PreH7 : ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l)))) (PreH8 : ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l)) (PreH9 : ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l)) (PreH10 : (((@Zlength Int) ((Znth i costs_l __default))) = k)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : ((0 : Int) <= c)) (PreH14 : (c < k)) (PreH15 : ((0 : Int) <= prev)) (PreH16 : (prev <= 1000000000)) (PreH17 : ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int)))) (PreH18 : ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000)) (PreH19 : ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000)) (PreH20 : (PaintHouseIIPrevSelection min1 min2 min1_color c prev)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i <= n)) (PreH23 : (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i < n)) (PreH26 : ((0 : Int) <= c)) (PreH27 : (c <= k)) (PreH28 : (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color)) ,
  (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
|--
  “ (1 <= n) ” &&
  “ (n <= 10000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 1000) ” &&
  “ ((n * k) <= 1000000) ” &&
  “ (((@Zlength (List Int)) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((@Eq Int) (k)) ((@List.map (List Int) Int) ((@Zlength Int)) (costs_l))) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((LE.le (α := Int)) ((0 : Int))))) costs_l) ” &&
  “ ((@Forall (List Int)) ((@Forall Int) (((GE.ge (α := Int)) (10000)))) costs_l) ” &&
  “ (((@Zlength Int) ((Znth i costs_l __default))) = k) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ ((0 : Int) <= (Znth c (Znth i costs_l __default) (0 : Int))) ” &&
  “ ((Znth c (Znth i costs_l __default) (0 : Int)) <= 10000) ” &&
  “ ((prev + (Znth c (Znth i costs_l __default) (0 : Int))) <= 1000000000) ” &&
  “ (PaintHouseIIPrevSelection min1 min2 min1_color c prev) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= k) ” &&
  “ (PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color) ”
  &&  (((row_ptr + (c * sizeof(INT)))) # Int |-> ((Znth c (Znth i costs_l __default) (0 : Int))))
  ** (intArray.missing_i row_ptr c (0 : Int) ((@Zlength Int) ((Znth i costs_l __default))) (Znth i costs_l __default))
  ** (intPtrArray2.missing_i costs n i row_ptr costs_l)
  ** (((costs + (i * sizeof(PTR)))) # Ptr |-> (row_ptr))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_paint_house_ii_safety_wit_1 : paint_house_ii_safety_wit_1 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_2 : paint_house_ii_safety_wit_2 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_3 : paint_house_ii_safety_wit_3 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_4 : paint_house_ii_safety_wit_4 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_5 : paint_house_ii_safety_wit_5 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_6 : paint_house_ii_safety_wit_6 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_7 : paint_house_ii_safety_wit_7 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_8 : paint_house_ii_safety_wit_8 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_9 : paint_house_ii_safety_wit_9 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_10 : paint_house_ii_safety_wit_10 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_11 : paint_house_ii_safety_wit_11 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_12 : paint_house_ii_safety_wit_12 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_13 : paint_house_ii_safety_wit_13 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_14 : paint_house_ii_safety_wit_14 (programVariables := programVariables)
  proof_of_paint_house_ii_safety_wit_15 : paint_house_ii_safety_wit_15 (programVariables := programVariables)
  proof_of_paint_house_ii_partial_solve_wit_1 : paint_house_ii_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_1 : paint_house_ii_entail_wit_1 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_2 : paint_house_ii_entail_wit_2 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_3_1 : paint_house_ii_entail_wit_3_1 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_3_2 : paint_house_ii_entail_wit_3_2 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_4_1 : paint_house_ii_entail_wit_4_1 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_4_2 : paint_house_ii_entail_wit_4_2 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_4_3 : paint_house_ii_entail_wit_4_3 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_5 : paint_house_ii_entail_wit_5 (programVariables := programVariables)
  proof_of_paint_house_ii_entail_wit_6 : paint_house_ii_entail_wit_6 (programVariables := programVariables)
  proof_of_paint_house_ii_return_wit_1 : paint_house_ii_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_goal
