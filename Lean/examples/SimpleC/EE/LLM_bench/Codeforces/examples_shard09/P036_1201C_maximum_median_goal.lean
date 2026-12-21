import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P036_1201C_maximum_median_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def cost_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  ((( &( "need" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** (intArray.full a n sorted)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def cost_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "need" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** (intArray.full a n sorted)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def cost_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "need" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** (intArray.full a n sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def cost_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (need + (m - (Znth i sorted (0 : Int))))) ”
) ∨
(
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (need + (m - (Znth i sorted (0 : Int))))) ”
)

noncomputable def cost_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ”

noncomputable def cost_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((-9223372036854775808) <= (need + (m - (Znth i sorted (0 : Int))))) ”

noncomputable def cost_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((m - (Znth i sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (m - (Znth i sorted (0 : Int)))) ”

noncomputable def cost_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> ((need + (m - (Znth i sorted (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def cost_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int64 |-> (m))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "need" ) )) # Int64 |-> ((need + (m - (Znth i sorted (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def cost_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  (intArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((Z.quot n 2) - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m (Z.quot n 2) (0 : Int)) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (Z.quot n 2) (0 : Int)) ” &&
  “ ((Z.quot n 2) <= n) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ”
  &&  emp
)

noncomputable def cost_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  (MedianCostPrefix sorted m (Z.quot n 2) (0 : Int))

noncomputable def cost_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  ((Z.quot n 2) <= n)

noncomputable def cost_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000)))) ,
  ((0 : Int) <= (Z.quot n 2))

noncomputable def cost_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((Z.quot n 2) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (need + (m - (Znth i sorted (0 : Int))))) ” &&
  “ ((need + (m - (Znth i sorted (0 : Int)))) <= (((i + 1) - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m (i + 1) (need + (m - (Znth i sorted (0 : Int))))) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (i + 1) (need + (m - (Znth i sorted (0 : Int))))) ”
  &&  emp
)

noncomputable def cost_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (MedianCostPrefix sorted m (i + 1) (need + (m - (Znth i sorted (0 : Int)))))

noncomputable def cost_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
)

noncomputable def cost_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  (need = (MedianRaiseCost (sorted) (m)))

noncomputable def cost_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
)

noncomputable def cost_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (need = (MedianRaiseCost (sorted) (m)))

noncomputable def cost_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (need : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : ((0 : Int) <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : ( AUXLib.mono_nondec  sorted)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH8 : (need = (MedianRaiseCost (sorted) (m)))) ,
  (intArray.full a n sorted)
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (intArray.full a n sorted)

noncomputable def cost_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((0 : Int) <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : ( AUXLib.mono_nondec  sorted)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : ((Z.quot n 2) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH14 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((Z.quot n 2) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= ((i - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m i need) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)

noncomputable def cost_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (sorted : (List Int)) (a : Int) (n : Int) (m : Int) (i : Int) (need : Int) ,
forall (PreH1 : ((Znth i sorted (0 : Int)) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((0 : Int) <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : ( AUXLib.mono_nondec  sorted)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((Z.quot n 2) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= need)) (PreH14 : (need <= ((i - (Z.quot n 2)) * 2000000000))) (PreH15 : (MedianCostPrefix sorted m i need)) ,
  (intArray.full a n sorted)
|--
  “ ((Znth i sorted (0 : Int)) < m) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (m <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((Z.quot n 2) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= ((i - (Z.quot n 2)) * 2000000000)) ” &&
  “ (MedianCostPrefix sorted m i need) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  ((( &( "hi" ) )) # Int64 |->_)
  ** (intArray.full a n sorted)
  ** ((( &( "lo" ) )) # Int64 |-> ((Znth (Z.quot n 2) sorted (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
|--
  “ (2000000000 <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= 2000000000) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  ((( &( "lo" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (intArray.full a n sorted)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  ((( &( "lo" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** (intArray.full a n sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((-9223372036854775808) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((((hi - lo) + 1) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ (((hi - lo) + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((hi - lo) + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((hi - lo) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (hi - lo)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

noncomputable def solver_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ ((-9223372036854775808) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
  ** ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n l1)
|--
  EX sorted : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) < n) ”
  &&  (intArray.full a n sorted)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((Z.quot n 2) < n) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 1000000000))) ” &&
  “ (((@Zlength Int) (l1)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((Z.quot n 2) < n)

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  ((0 : Int) <= (Z.quot n 2))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j l1 (0 : Int))) ∧ ((Znth j l1 (0 : Int)) <= 1000000000)))

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength Int) (values)))) ,
  (((@Zlength Int) (l1)) = n)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= (Znth (Z.quot n 2) sorted (0 : Int))) ” &&
  “ ((Znth (Z.quot n 2) sorted (0 : Int)) <= 2000000000) ” &&
  “ (2000000000 <= 2000000000) ” &&
  “ (MedianSearchBounds values k (Znth (Z.quot n 2) sorted (0 : Int)) 2000000000) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k (Znth (Z.quot n 2) sorted (0 : Int)) 2000000000) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  (MedianSearchBounds values k (Znth (Z.quot n 2) sorted (0 : Int)) 2000000000)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 2000000000) ” &&
  “ (MedianSearchBounds values k (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k (lo + (Z.quot ((hi - lo) + 1) 2)) hi) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (1 <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (MedianSearchBounds values k (lo + (Z.quot ((hi - lo) + 1) 2)) hi)

noncomputable def solver_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi)

noncomputable def solver_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (1 <= (lo + (Z.quot ((hi - lo) + 1) 2)))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted_2 (0 : Int))) ∧ ((Znth j sorted_2 (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_2) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (MedianSearchBounds values k lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ (MedianSearchBounds values k lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (MedianSearchBounds values k lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1))

noncomputable def solver_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 2000000000)

noncomputable def solver_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (Z.quot ((hi - lo) + 1) 2)))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (sorted)) = n)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH12 : (Permutation values sorted)) (PreH13 : ( AUXLib.mono_nondec  sorted)) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi)) ,
  (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
|--
  EX a_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.Spec  k values lo) ” &&
  “ (Permutation values a_after) ”
  &&  (intArray.full a n a_after)
) ∨
(
forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.Spec  k values lo) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.Spec  k values lo)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH7 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (values))) ”
  &&  (intArray.full a n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (sorted)) = n)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH9 : (Permutation values sorted)) (PreH10 : ( AUXLib.mono_nondec  sorted)) (PreH11 : ((0 : Int) <= (Z.quot n 2))) (PreH12 : ((Z.quot n 2) < n)) ,
  (intArray.full a n sorted)
|--
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ ((0 : Int) <= (Z.quot n 2)) ” &&
  “ ((Z.quot n 2) < n) ”
  &&  (((a + ((Z.quot n 2) * sizeof(INT)))) # Int |-> ((Znth (Z.quot n 2) sorted (0 : Int))))
  ** (intArray.missing_i a (Z.quot n 2) (0 : Int) n sorted)

noncomputable def solver_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH5 : (hi >= (-9223372036854775808))) (PreH6 : (lo >= (-9223372036854775808))) (PreH7 : (k >= (-9223372036854775808))) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Int) (values)))) (PreH18 : (((@Zlength Int) (sorted)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH20 : (Permutation values sorted)) (PreH21 : ( AUXLib.mono_nondec  sorted)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ”
)

noncomputable def solver_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH5 : (hi >= (-9223372036854775808))) (PreH6 : (lo >= (-9223372036854775808))) (PreH7 : (k >= (-9223372036854775808))) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Int) (values)))) (PreH18 : (((@Zlength Int) (sorted)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH20 : (Permutation values sorted)) (PreH21 : ( AUXLib.mono_nondec  sorted)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def solver_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= 9223372036854775807)) (PreH2 : (lo <= 9223372036854775807)) (PreH3 : (k <= 9223372036854775807)) (PreH4 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 9223372036854775807)) (PreH5 : (hi >= (-9223372036854775808))) (PreH6 : (lo >= (-9223372036854775808))) (PreH7 : (k >= (-9223372036854775808))) (PreH8 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= (-9223372036854775808))) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values)) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Int) (values)))) (PreH18 : (((@Zlength Int) (sorted)) = n)) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH20 : (Permutation values sorted)) (PreH21 : ( AUXLib.mono_nondec  sorted)) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi)) ,
  ((( &( "mid" ) )) # Int64 |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int64 |-> (k))
  ** ((( &( "lo" ) )) # Int64 |-> (lo))
  ** ((( &( "hi" ) )) # Int64 |-> (hi))
  ** (intArray.full a n sorted)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ”

noncomputable def solver_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (k : Int) (sorted : (List Int)) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (sorted)) = n)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000)))) (PreH10 : (Permutation values sorted)) (PreH11 : ( AUXLib.mono_nondec  sorted)) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi)) ,
  (intArray.full a n sorted)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 2000000000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i sorted (0 : Int))) ∧ ((Znth i sorted (0 : Int)) <= 1000000000))) ” &&
  “ (lo < hi) ” &&
  “ (1 <= k) ” &&
  “ (k <= 1000000000) ” &&
  “ (Pre k values) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> ((1 <= (Znth j sorted (0 : Int))) ∧ ((Znth j sorted (0 : Int)) <= 1000000000))) ” &&
  “ (Permutation values sorted) ” &&
  “ ( AUXLib.mono_nondec  sorted) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 2000000000) ” &&
  “ (MedianSearchBounds values k lo hi) ”
  &&  (intArray.full a n sorted)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_3_pure (programVariables := programVariables) -> solver_partial_solve_wit_3_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_cost_safety_wit_1 : cost_safety_wit_1 (programVariables := programVariables)
  proof_of_cost_safety_wit_2 : cost_safety_wit_2 (programVariables := programVariables)
  proof_of_cost_safety_wit_3 : cost_safety_wit_3 (programVariables := programVariables)
  proof_of_cost_safety_wit_5 : cost_safety_wit_5 (programVariables := programVariables)
  proof_of_cost_safety_wit_6 : cost_safety_wit_6 (programVariables := programVariables)
  proof_of_cost_safety_wit_7 : cost_safety_wit_7 (programVariables := programVariables)
  proof_of_cost_return_wit_1 : cost_return_wit_1 (programVariables := programVariables)
  proof_of_cost_partial_solve_wit_1 : cost_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_cost_partial_solve_wit_2 : cost_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_cost_safety_wit_4 : cost_safety_wit_4 (programVariables := programVariables)
  proof_of_cost_entail_wit_1 : cost_entail_wit_1 (programVariables := programVariables)
  proof_of_cost_entail_wit_2 : cost_entail_wit_2 (programVariables := programVariables)
  proof_of_cost_entail_wit_3_1 : cost_entail_wit_3_1 (programVariables := programVariables)
  proof_of_cost_entail_wit_3_2 : cost_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_goal
