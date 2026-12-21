import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program
import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program
open SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib
open SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P5020_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sort_coins_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : ((0 : Int) <= j)) (PreH6 : (j <= i)) (PreH7 : (1 <= x)) (PreH8 : (x <= 25000)) (PreH9 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH11 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH12 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH13 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n current)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_coins_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n current)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def sort_coins_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full a n current)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def sort_coins_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def sort_coins_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "x" ) )) # Int |-> (x))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_coins_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sort_coins_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_coins_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (intArray.full a n input)
|--
  EX current : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (Permutation input current) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (1) (current))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (intArray.full a n current)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  TT && emp 
|--
  “ (increasing ((@sublist Int) ((0 : Int)) (1) (input))) ” &&
  “ (Permutation input input) ”
  &&  emp
)

noncomputable def sort_coins_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (increasing ((@sublist Int) ((0 : Int)) (1) (input)))

noncomputable def sort_coins_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (Permutation input input)

noncomputable def sort_coins_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  EX current_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= i) ” &&
  “ (1 <= (Znth i current (0 : Int))) ” &&
  “ ((Znth i current (0 : Int)) <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (i) ((Znth i current (0 : Int))) (current_2))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (current_2))) ” &&
  “ (increasing ((@sublist Int) ((i + 1)) ((i + 1)) (current_2))) ” &&
  “ forall (p : Int), (((i < p) ∧ (p <= i)) -> ((Znth i current (0 : Int)) < (Znth p current_2 (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i < q)) ∧ (q <= i)) -> ((Znth p current_2 (0 : Int)) <= (Znth q current_2 (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current_2) ”
  &&  (intArray.full a n current_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ forall (p : Int), (((i < p) ∧ (p <= i)) -> ((Znth i current (0 : Int)) < (Znth p current (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) ((i + 1)) ((i + 1)) (current))) ” &&
  “ (Permutation input ((@replace_Znth Int) (i) ((Znth i current (0 : Int))) (current))) ” &&
  “ ((Znth i current (0 : Int)) <= 25000) ” &&
  “ (1 <= (Znth i current (0 : Int))) ”
  &&  emp
)

noncomputable def sort_coins_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))

noncomputable def sort_coins_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  forall (p : Int), (((i < p) ∧ (p <= i)) -> ((Znth i current (0 : Int)) < (Znth p current (0 : Int))))

noncomputable def sort_coins_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing ((@sublist Int) ((i + 1)) ((i + 1)) (current)))

noncomputable def sort_coins_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (Permutation input ((@replace_Znth Int) (i) ((Znth i current (0 : Int))) (current)))

noncomputable def sort_coins_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((Znth i current (0 : Int)) <= 25000)

noncomputable def sort_coins_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (1 <= (Znth i current (0 : Int)))

noncomputable def sort_coins_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))
|--
  EX current_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) ((j - 1)) (x) (current_2))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((j - 1)) (current_2))) ” &&
  “ (increasing ((@sublist Int) (((j - 1) + 1)) ((i + 1)) (current_2))) ” &&
  “ forall (p : Int), ((((j - 1) < p) ∧ (p <= i)) -> (x < (Znth p current_2 (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (j - 1))) ∧ ((j - 1) < q)) ∧ (q <= i)) -> ((Znth p current_2 (0 : Int)) <= (Znth q current_2 (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current_2) ”
  &&  (intArray.full a n current_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (j - 1))) ∧ ((j - 1) < q)) ∧ (q <= i)) -> ((Znth p ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int)) <= (Znth q ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int)))) ” &&
  “ forall (p : Int), ((((j - 1) < p) ∧ (p <= i)) -> (x < (Znth p ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) (((j - 1) + 1)) ((i + 1)) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current))))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((j - 1)) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current))))) ” &&
  “ (Permutation input ((@replace_Znth Int) ((j - 1)) (x) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current))))) ”
  &&  emp
)

noncomputable def sort_coins_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))

noncomputable def sort_coins_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))

noncomputable def sort_coins_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (j - 1))) ∧ ((j - 1) < q)) ∧ (q <= i)) -> ((Znth p ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int)) <= (Znth q ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int))))

noncomputable def sort_coins_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  forall (p : Int), ((((j - 1) < p) ∧ (p <= i)) -> (x < (Znth p ((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)) (0 : Int))))

noncomputable def sort_coins_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing ((@sublist Int) (((j - 1) + 1)) ((i + 1)) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))))

noncomputable def sort_coins_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing ((@sublist Int) ((0 : Int)) ((j - 1)) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))))

noncomputable def sort_coins_entail_wit_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (Permutation input ((@replace_Znth Int) ((j - 1)) (x) (((@replace_Znth Int) (j) ((Znth (j - 1) current (0 : Int))) (current)))))

noncomputable def sort_coins_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
|--
  EX current_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (Permutation input current_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (current_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current_2) ”
  &&  (intArray.full a n current_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (j) (x) (current))))) ”
  &&  emp
)

noncomputable def sort_coins_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) (x) (current)))

noncomputable def sort_coins_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) (x) (current)))

noncomputable def sort_coins_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (j) (x) (current)))))

noncomputable def sort_coins_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n ((@replace_Znth Int) (j) (x) (current)))
|--
  EX current_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (Permutation input current_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (current_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current_2) ”
  &&  (intArray.full a n current_2)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (j) (x) (current))))) ”
  &&  emp
)

noncomputable def sort_coins_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (25000)) ((@replace_Znth Int) (j) (x) (current)))

noncomputable def sort_coins_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  ((@Forall Int) ((LE.le (α := Int)) (1)) ((@replace_Znth Int) (j) (x) (current)))

noncomputable def sort_coins_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (((@replace_Znth Int) (j) (x) (current)))))

noncomputable def sort_coins_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  EX sorted : (List Int),
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) sorted) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  TT && emp 
|--
  “ (increasing current) ”
  &&  emp
)

noncomputable def sort_coins_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (increasing current)

noncomputable def sort_coins_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (current)))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (Permutation input current) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (current))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i current (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n current)

noncomputable def sort_coins_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ (j > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (j) (current))) ” &&
  “ (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current))) ” &&
  “ forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) current (0 : Int))))
  ** (intArray.missing_i a (j - 1) (0 : Int) n current)

noncomputable def sort_coins_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ ((Znth (j - 1) current (0 : Int)) > x) ” &&
  “ (j > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (j) (current))) ” &&
  “ (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current))) ” &&
  “ forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) current (0 : Int))))
  ** (intArray.missing_i a (j - 1) (0 : Int) n current)

noncomputable def sort_coins_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) > x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ ((Znth (j - 1) current (0 : Int)) > x) ” &&
  “ (j > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (j) (current))) ” &&
  “ (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current))) ” &&
  “ forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a j (0 : Int) n current)

noncomputable def sort_coins_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : (j <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : ((0 : Int) <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH12 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH13 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH14 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ (j <= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (j) (current))) ” &&
  “ (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current))) ” &&
  “ forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a j (0 : Int) n current)

noncomputable def sort_coins_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (current : (List Int)) (i : Int) (j : Int) (x : Int) ,
forall (PreH1 : ((Znth (j - 1) current (0 : Int)) <= x)) (PreH2 : (j > (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Int) (j) (x) (current)))) (PreH12 : (increasing ((@sublist Int) ((0 : Int)) (j) (current)))) (PreH13 : (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current)))) (PreH14 : forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int))))) (PreH15 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int))))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) current)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) current)) ,
  (intArray.full a n current)
|--
  “ ((Znth (j - 1) current (0 : Int)) <= x) ” &&
  “ (j > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= x) ” &&
  “ (x <= 25000) ” &&
  “ (Permutation input ((@replace_Znth Int) (j) (x) (current))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (j) (current))) ” &&
  “ (increasing ((@sublist Int) ((j + 1)) ((i + 1)) (current))) ” &&
  “ forall (p : Int), (((j < p) ∧ (p <= i)) -> (x < (Znth p current (0 : Int)))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < j)) ∧ (j < q)) ∧ (q <= i)) -> ((Znth p current (0 : Int)) <= (Znth q current (0 : Int)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) current) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) current) ”
  &&  (((a + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a j (0 : Int) n current)

noncomputable def P5020_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  ((( &( "limit" ) )) # Int |->_)
  ** (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** (intArray.full_shape work 25001)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def P5020_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  ((( &( "limit" ) )) # Int |->_)
  ** (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** (intArray.full_shape work 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  ((( &( "s" ) )) # Int |->_)
  ** (intArray.full a n sorted)
  ** ((( &( "limit" ) )) # Int |-> ((Znth (n - 1) sorted (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** (intArray.full_shape work 25001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full work 25001 ((@replace_Znth Int) (s) ((0 : Int)) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full a n coins)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def P5020_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full work 25001 ((@replace_Znth Int) (s) ((0 : Int)) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full a n coins)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full a n coins)
  ** (intArray.full work 25001 table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** (intArray.full a n coins)
  ** (intArray.full work 25001 table)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** (intArray.full a n coins)
  ** (intArray.full work 25001 table)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** (intArray.full work 25001 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** (intArray.full a n coins)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full work 25001 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** (intArray.full a n coins)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= limit)) (PreH4 : (limit <= 25000)) (PreH5 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH6 : (Permutation input coins)) (PreH7 : (increasing coins)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (coin = (Znth i coins (0 : Int)))) (PreH13 : (1 <= coin)) (PreH14 : (coin <= limit)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH18 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((answer + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer + 1)) ”

noncomputable def P5020_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((s - coin) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s - coin)) ”

noncomputable def P5020_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P5020_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) ((@replace_Znth Int) (s) (1) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def P5020_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) ((@replace_Znth Int) (s) (1) (table)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) = (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def P5020_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) = (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "coin" ) )) # Int |-> (coin))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def P5020_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "work" ) )) # Ptr |-> (work))
  ** ((( &( "limit" ) )) # Int |-> (limit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P5020_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (intArray.full a n sorted)
  ** (intArray.full_shape work 25001)
|--
  EX coins : (List Int), EX table : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= (Znth (n - 1) sorted (0 : Int))) ” &&
  “ ((Znth (n - 1) sorted (0 : Int)) <= 25000) ” &&
  “ ((Znth (n - 1) sorted (0 : Int)) = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth (n - 1) sorted (0 : Int)) + 1)) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (table))) ”
  &&  (intArray.full a n coins)
  ** (intArray.full work 25001 table)
) ∨
(
forall (input : (List Int)) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (intArray.full_shape work 25001)
|--
  EX table : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= (Znth (n - 1) sorted (0 : Int))) ” &&
  “ ((Znth (n - 1) sorted (0 : Int)) <= 25000) ” &&
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) sorted) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((Znth (n - 1) sorted (0 : Int)) + 1)) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (table))) ”
  &&  (intArray.full work 25001 table)
)

noncomputable def P5020_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full work 25001 ((@replace_Znth Int) (s) ((0 : Int)) (table)))
  ** (intArray.full a n coins)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= (limit + 1)) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((s + 1)) (table_2))) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work 25001 table_2)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((s + 1)) (((@replace_Znth Int) (s) ((0 : Int)) (table))))) ”
  &&  emp
)

noncomputable def P5020_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) ((s + 1)) (((@replace_Znth Int) (s) ((0 : Int)) (table)))))

noncomputable def P5020_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full work 25001 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
  ** (intArray.full a n coins)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins_2)) (0 : Int)) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins_2)) table_2 (limit + 1)) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full work 25001 ((@replace_Znth Int) ((0 : Int)) (1) (table)))
|--
  EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins)) (0 : Int)) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((0 : Int)) (coins)) table_2 (limit + 1)) ”
  &&  (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
)

noncomputable def P5020_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i coins (0 : Int)) = (Znth i coins_2 (0 : Int))) ” &&
  “ (1 <= (Znth i coins (0 : Int))) ” &&
  “ ((Znth i coins (0 : Int)) <= limit) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= i) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins_2)) answer) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins_2)) table_2 (limit + 1)) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  TT && emp 
|--
  “ ((Znth i coins (0 : Int)) <= limit) ” &&
  “ (1 <= (Znth i coins (0 : Int))) ”
  &&  emp
)

noncomputable def P5020_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  ((Znth i coins (0 : Int)) <= limit)

noncomputable def P5020_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (1 <= (Znth i coins (0 : Int)))

noncomputable def P5020_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full work (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins_2 (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= coin) ” &&
  “ (coin <= (limit + 1)) ” &&
  “ ((0 : Int) <= (answer + 1)) ” &&
  “ ((answer + 1) <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) (answer + 1)) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_2)) coin table_2 coin limit) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table coin limit) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) (answer + 1)) ”
  &&  emp
)

noncomputable def P5020_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table coin limit)

noncomputable def P5020_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) (answer + 1))

noncomputable def P5020_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full work (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins_2 (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= coin) ” &&
  “ (coin <= (limit + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) answer) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_2)) coin table_2 coin limit) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table coin limit) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer) ”
  &&  emp
)

noncomputable def P5020_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table coin limit)

noncomputable def P5020_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : ((Znth coin table (0 : Int)) ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH19 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)

noncomputable def P5020_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) ((@replace_Znth Int) (s) (1) (table)))
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins_2 (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= (s + 1)) ” &&
  “ ((s + 1) <= (limit + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) answer) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_2)) coin table_2 (s + 1) limit) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin ((@replace_Znth Int) (s) (1) (table)) (s + 1) limit) ”
  &&  emp
)

noncomputable def P5020_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin ((@replace_Znth Int) (s) (1) (table)) (s + 1) limit)

noncomputable def P5020_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) = (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins_2 (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= (s + 1)) ” &&
  “ ((s + 1) <= (limit + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) answer) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins_2)) coin table_2 (s + 1) limit) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) = (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table (s + 1) limit) ”
  &&  emp
)

noncomputable def P5020_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) = (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table (s + 1) limit)

noncomputable def P5020_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  EX coins_2 : (List Int), EX table_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins_2 (0 : Int))) ” &&
  “ (Permutation input coins_2) ” &&
  “ (increasing coins_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) answer) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins_2)) table_2 (limit + 1)) ”
  &&  (intArray.full a n coins_2)
  ** (intArray.full work (limit + 1) table_2)
  ** (intArray.seg_shape work (limit + 1) 25001)
) ∨
(
forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) table (limit + 1)) ”
  &&  emp
)

noncomputable def P5020_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (DpReachableTable ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) table (limit + 1))

noncomputable def P5020_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (MinimumMoneyTypes input answer) ”
  &&  (intArray.full_shape a n)
  ** (intArray.full_shape work 25001)
) ∨
(
forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (MinimumMoneyTypes input answer) ”
  &&  (intArray.full_shape a n)
  ** (intArray.full_shape work 25001)
)

noncomputable def P5020_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (MinimumMoneyTypes input answer) ”

noncomputable def P5020_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  (intArray.full_shape a n)
  ** (intArray.full_shape work 25001)

noncomputable def P5020_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@NoDup Int) input)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (intArray.full a n input)
  ** (intArray.full_shape work 25001)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) input) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((@NoDup Int) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) input) ”
  &&  (intArray.full a n input)
  ** (intArray.full_shape work 25001)

noncomputable def P5020_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : ((@Forall Int) ((LE.le (α := Int)) (1)) sorted)) (PreH4 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Int) input)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) input)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) input)) ,
  (intArray.full a n sorted)
  ** (intArray.full_shape work 25001)
|--
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) sorted) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) sorted) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((@NoDup Int) input) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) input) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) input) ”
  &&  (((a + ((n - 1) * sizeof(INT)))) # Int |-> ((Znth (n - 1) sorted (0 : Int))))
  ** (intArray.missing_i a (n - 1) (0 : Int) n sorted)
  ** (intArray.full_shape work 25001)

noncomputable def P5020_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full a n coins)
  ** (intArray.full work 25001 table)
|--
  “ (s <= limit) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= (limit + 1)) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table))) ”
  &&  (((work + (s * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i work s (0 : Int) 25001 table)
  ** (intArray.full a n coins)

noncomputable def P5020_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (s : Int) ,
forall (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= s)) (PreH12 : (s <= (limit + 1))) (PreH13 : ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table)))) ,
  (intArray.full a n coins)
  ** (intArray.full work 25001 table)
|--
  “ (s > limit) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= (limit + 1)) ” &&
  “ ((@Forall Int) ( Eq  ((0 : Int))) ((@sublist Int) ((0 : Int)) (s) (table))) ”
  &&  (((work + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i work (0 : Int) (0 : Int) 25001 table)
  ** (intArray.full a n coins)

noncomputable def P5020_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH16 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= i) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1)) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i coins (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)

noncomputable def P5020_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= limit)) (PreH4 : (limit <= 25000)) (PreH5 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH6 : (Permutation input coins)) (PreH7 : (increasing coins)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (coin = (Znth i coins (0 : Int)))) (PreH13 : (1 <= coin)) (PreH14 : (coin <= limit)) (PreH15 : ((0 : Int) <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer)) (PreH18 : (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1))) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= i) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) (i) (coins)) answer) ” &&
  “ (DpReachableTable ((@sublist Int) ((0 : Int)) (i) (coins)) table (limit + 1)) ”
  &&  (((work + (coin * sizeof(INT)))) # Int |-> ((Znth coin table (0 : Int))))
  ** (intArray.missing_i work coin (0 : Int) (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)

noncomputable def P5020_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH7 : (Permutation input coins)) (PreH8 : (increasing coins)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins (0 : Int)))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= (i + 1))) (PreH20 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH21 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full a n coins)
  ** (intArray.full work (limit + 1) table)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ (s <= limit) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= s) ” &&
  “ (s <= (limit + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit) ”
  &&  (((work + ((s - coin) * sizeof(INT)))) # Int |-> ((Znth (s - coin) table (0 : Int))))
  ** (intArray.missing_i work (s - coin) (0 : Int) (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)

noncomputable def P5020_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (work : Int) (coins : (List Int)) (table : (List Int)) (limit : Int) (i : Int) (coin : Int) (s : Int) (answer : Int) ,
forall (PreH1 : ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int))) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1) coins (0 : Int)))) (PreH8 : (Permutation input coins)) (PreH9 : (increasing coins)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) coins)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins (0 : Int)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= (i + 1))) (PreH21 : (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer)) (PreH22 : (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit)) ,
  (intArray.full work (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)
|--
  “ ((Znth (s - coin) table (0 : Int)) ≠ (0 : Int)) ” &&
  “ (s <= limit) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (1 <= limit) ” &&
  “ (limit <= 25000) ” &&
  “ (limit = (Znth (n - 1) coins (0 : Int))) ” &&
  “ (Permutation input coins) ” &&
  “ (increasing coins) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) coins) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (25000)) coins) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (coin = (Znth i coins (0 : Int))) ” &&
  “ (1 <= coin) ” &&
  “ (coin <= limit) ” &&
  “ (coin <= s) ” &&
  “ (s <= (limit + 1)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (i + 1)) ” &&
  “ (MinimumMoneyTypes ((@sublist Int) ((0 : Int)) ((i + 1)) (coins)) answer) ” &&
  “ (DpCoinInnerProgress ((@sublist Int) ((0 : Int)) (i) (coins)) coin table s limit) ”
  &&  (((work + (s * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i work s (0 : Int) (limit + 1) table)
  ** (intArray.full a n coins)
  ** (intArray.seg_shape work (limit + 1) 25001)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sort_coins_safety_wit_1 : sort_coins_safety_wit_1 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_2 : sort_coins_safety_wit_2 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_3 : sort_coins_safety_wit_3 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_4 : sort_coins_safety_wit_4 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_5 : sort_coins_safety_wit_5 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_6 : sort_coins_safety_wit_6 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_7 : sort_coins_safety_wit_7 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_8 : sort_coins_safety_wit_8 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_9 : sort_coins_safety_wit_9 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_10 : sort_coins_safety_wit_10 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_11 : sort_coins_safety_wit_11 (programVariables := programVariables)
  proof_of_sort_coins_safety_wit_12 : sort_coins_safety_wit_12 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_1 : sort_coins_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_2 : sort_coins_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_3 : sort_coins_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_4 : sort_coins_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_5 : sort_coins_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sort_coins_partial_solve_wit_6 : sort_coins_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_P5020_safety_wit_1 : P5020_safety_wit_1 (programVariables := programVariables)
  proof_of_P5020_safety_wit_2 : P5020_safety_wit_2 (programVariables := programVariables)
  proof_of_P5020_safety_wit_3 : P5020_safety_wit_3 (programVariables := programVariables)
  proof_of_P5020_safety_wit_4 : P5020_safety_wit_4 (programVariables := programVariables)
  proof_of_P5020_safety_wit_5 : P5020_safety_wit_5 (programVariables := programVariables)
  proof_of_P5020_safety_wit_6 : P5020_safety_wit_6 (programVariables := programVariables)
  proof_of_P5020_safety_wit_7 : P5020_safety_wit_7 (programVariables := programVariables)
  proof_of_P5020_safety_wit_8 : P5020_safety_wit_8 (programVariables := programVariables)
  proof_of_P5020_safety_wit_9 : P5020_safety_wit_9 (programVariables := programVariables)
  proof_of_P5020_safety_wit_10 : P5020_safety_wit_10 (programVariables := programVariables)
  proof_of_P5020_safety_wit_11 : P5020_safety_wit_11 (programVariables := programVariables)
  proof_of_P5020_safety_wit_12 : P5020_safety_wit_12 (programVariables := programVariables)
  proof_of_P5020_safety_wit_13 : P5020_safety_wit_13 (programVariables := programVariables)
  proof_of_P5020_safety_wit_14 : P5020_safety_wit_14 (programVariables := programVariables)
  proof_of_P5020_safety_wit_15 : P5020_safety_wit_15 (programVariables := programVariables)
  proof_of_P5020_safety_wit_16 : P5020_safety_wit_16 (programVariables := programVariables)
  proof_of_P5020_safety_wit_17 : P5020_safety_wit_17 (programVariables := programVariables)
  proof_of_P5020_safety_wit_18 : P5020_safety_wit_18 (programVariables := programVariables)
  proof_of_P5020_safety_wit_19 : P5020_safety_wit_19 (programVariables := programVariables)
  proof_of_P5020_safety_wit_20 : P5020_safety_wit_20 (programVariables := programVariables)
  proof_of_P5020_safety_wit_21 : P5020_safety_wit_21 (programVariables := programVariables)
  proof_of_P5020_safety_wit_22 : P5020_safety_wit_22 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_1 : P5020_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_2 : P5020_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_3 : P5020_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_4 : P5020_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_5 : P5020_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_6 : P5020_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_7 : P5020_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_P5020_partial_solve_wit_8 : P5020_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sort_coins_entail_wit_1 : sort_coins_entail_wit_1 (programVariables := programVariables)
  proof_of_sort_coins_entail_wit_2 : sort_coins_entail_wit_2 (programVariables := programVariables)
  proof_of_sort_coins_entail_wit_3 : sort_coins_entail_wit_3 (programVariables := programVariables)
  proof_of_sort_coins_entail_wit_4_1 : sort_coins_entail_wit_4_1 (programVariables := programVariables)
  proof_of_sort_coins_entail_wit_4_2 : sort_coins_entail_wit_4_2 (programVariables := programVariables)
  proof_of_sort_coins_return_wit_1 : sort_coins_return_wit_1 (programVariables := programVariables)
  proof_of_P5020_entail_wit_1 : P5020_entail_wit_1 (programVariables := programVariables)
  proof_of_P5020_entail_wit_2 : P5020_entail_wit_2 (programVariables := programVariables)
  proof_of_P5020_entail_wit_3 : P5020_entail_wit_3 (programVariables := programVariables)
  proof_of_P5020_entail_wit_4 : P5020_entail_wit_4 (programVariables := programVariables)
  proof_of_P5020_entail_wit_5_1 : P5020_entail_wit_5_1 (programVariables := programVariables)
  proof_of_P5020_entail_wit_5_2 : P5020_entail_wit_5_2 (programVariables := programVariables)
  proof_of_P5020_entail_wit_6_1 : P5020_entail_wit_6_1 (programVariables := programVariables)
  proof_of_P5020_entail_wit_6_2 : P5020_entail_wit_6_2 (programVariables := programVariables)
  proof_of_P5020_entail_wit_7 : P5020_entail_wit_7 (programVariables := programVariables)
  proof_of_P5020_return_wit_1 : P5020_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_goal
