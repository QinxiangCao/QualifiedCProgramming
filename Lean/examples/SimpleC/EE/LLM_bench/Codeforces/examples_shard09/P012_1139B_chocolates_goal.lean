import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P012_1139B_chocolates_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "prev" ) )) # Int64 |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (n = ((@Zlength Int) (values)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : ((-1) <= i)) (PreH6 : (i < n)) (PreH7 : ((0 : Int) <= total)) (PreH8 : (total <= (((n - i) - 1) * 1000000000))) (PreH9 : ((0 : Int) <= prev)) (PreH10 : (prev <= 1000000000)) (PreH11 : (SuffixDominantState values (i + 1) total prev)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
  ** (intArray.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (((n - i) - 1) * 1000000000))) (PreH10 : ((0 : Int) <= prev)) (PreH11 : (prev <= 1000000000)) (PreH12 : (SuffixDominantState values (i + 1) total prev)) ,
  ((( &( "take" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
  ** (intArray.full a n values)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (((n - i) - 1) * 1000000000))) (PreH10 : ((0 : Int) <= prev)) (PreH11 : (prev <= 1000000000)) (PreH12 : (SuffixDominantState values (i + 1) total prev)) ,
  ((( &( "take" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i ≠ (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  ((( &( "take" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
  ** (intArray.full a n values)
|--
  “ ((prev - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (prev - 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i ≠ (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  ((( &( "take" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH2 : (i ≠ (n - 1))) (PreH3 : (i >= (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= (((n - i) - 1) * 1000000000))) (PreH12 : ((0 : Int) <= prev)) (PreH13 : (prev <= 1000000000)) (PreH14 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH2 : (i ≠ (n - 1))) (PreH3 : (i >= (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= (((n - i) - 1) * 1000000000))) (PreH12 : ((0 : Int) <= prev)) (PreH13 : (prev <= 1000000000)) (PreH14 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((prev - 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((prev - 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((total + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((total + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (0 : Int))) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((total + (0 : Int)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (0 : Int))) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((Znth i values (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((total + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "take" ) )) # Int64 |-> ((prev - 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "prev" ) )) # Int64 |-> (prev))
|--
  “ ((total + (prev - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (prev - 1))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
  ** ((( &( "prev" ) )) # Int64 |-> ((Znth i values (0 : Int))))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
  ** ((( &( "prev" ) )) # Int64 |-> ((Znth i values (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (0 : Int))))
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (0 : Int))))
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (0 : Int))))
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (0 : Int))))
  ** ((( &( "prev" ) )) # Int64 |-> ((0 : Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
  ** ((( &( "prev" ) )) # Int64 |-> ((Znth i values (0 : Int))))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
  ** ((( &( "prev" ) )) # Int64 |-> ((Znth i values (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (prev - 1))))
  ** ((( &( "prev" ) )) # Int64 |-> ((prev - 1)))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (prev - 1))))
  ** ((( &( "prev" ) )) # Int64 |-> ((prev - 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((n - (n - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (SuffixDominantState values ((n - 1) + 1) (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ (SuffixDominantState values ((n - 1) + 1) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (SuffixDominantState values ((n - 1) + 1) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) <= (((n - (i - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (SuffixDominantState values ((i - 1) + 1) (total + (Znth i values (0 : Int))) (Znth i values (0 : Int))) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (SuffixDominantState values (((n - 1) - 1) + 1) (total + (Znth (n - 1) values (0 : Int))) (Znth (n - 1) values (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (SuffixDominantState values (((n - 1) - 1) + 1) (total + (Znth (n - 1) values (0 : Int))) (Znth (n - 1) values (0 : Int)))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (total + (0 : Int))) ” &&
  “ ((total + (0 : Int)) <= (((n - (i - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) < (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int))

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (total + (0 : Int))) ” &&
  “ ((total + (0 : Int)) <= (((n - (i - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) < (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (SuffixDominantState values ((i - 1) + 1) (total + (0 : Int)) (0 : Int))

noncomputable def solver_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) <= (((n - (i - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (Znth i values (0 : Int))) ” &&
  “ ((Znth i values (0 : Int)) <= 1000000000) ” &&
  “ (SuffixDominantState values ((i - 1) + 1) (total + (Znth i values (0 : Int))) (Znth i values (0 : Int))) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (SuffixDominantState values ((i - 1) + 1) (total + (Znth i values (0 : Int))) (Znth i values (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) >= (0 : Int))) (PreH2 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (SuffixDominantState values ((i - 1) + 1) (total + (Znth i values (0 : Int))) (Znth i values (0 : Int)))

noncomputable def solver_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (total + (prev - 1))) ” &&
  “ ((total + (prev - 1)) <= (((n - (i - 1)) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= (prev - 1)) ” &&
  “ ((prev - 1) <= 1000000000) ” &&
  “ (SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1)) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) >= (0 : Int))) (PreH2 : ((prev - 1) <= (Znth i values (0 : Int)))) (PreH3 : (i ≠ (n - 1))) (PreH4 : (i >= (0 : Int))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH9 : ((-1) <= i)) (PreH10 : (i < n)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= (((n - i) - 1) * 1000000000))) (PreH13 : ((0 : Int) <= prev)) (PreH14 : (prev <= 1000000000)) (PreH15 : (SuffixDominantState values (i + 1) total prev)) ,
  (SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (((n - i) - 1) * 1000000000))) (PreH10 : ((0 : Int) <= prev)) (PreH11 : (prev <= 1000000000)) (PreH12 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (Spec values total) ”
  &&  (intArray.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (((n - i) - 1) * 1000000000))) (PreH10 : ((0 : Int) <= prev)) (PreH11 : (prev <= 1000000000)) (PreH12 : (SuffixDominantState values (i + 1) total prev)) ,
  TT && emp 
|--
  “ (Spec values total) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (n = ((@Zlength Int) (values)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : ((-1) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (((n - i) - 1) * 1000000000))) (PreH10 : ((0 : Int) <= prev)) (PreH11 : (prev <= 1000000000)) (PreH12 : (SuffixDominantState values (i + 1) total prev)) ,
  (Spec values total)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i = (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (i = (n - 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((n - i) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ (SuffixDominantState values (i + 1) total prev) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : (i ≠ (n - 1))) (PreH2 : (i >= (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : ((-1) <= i)) (PreH8 : (i < n)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= (((n - i) - 1) * 1000000000))) (PreH11 : ((0 : Int) <= prev)) (PreH12 : (prev <= 1000000000)) (PreH13 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ (i ≠ (n - 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((n - i) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ (SuffixDominantState values (i + 1) total prev) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) (prev : Int) ,
forall (PreH1 : ((prev - 1) > (Znth i values (0 : Int)))) (PreH2 : (i ≠ (n - 1))) (PreH3 : (i >= (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH8 : ((-1) <= i)) (PreH9 : (i < n)) (PreH10 : ((0 : Int) <= total)) (PreH11 : (total <= (((n - i) - 1) * 1000000000))) (PreH12 : ((0 : Int) <= prev)) (PreH13 : (prev <= 1000000000)) (PreH14 : (SuffixDominantState values (i + 1) total prev)) ,
  (intArray.full a n values)
|--
  “ ((prev - 1) > (Znth i values (0 : Int))) ” &&
  “ (i ≠ (n - 1)) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ ((-1) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((n - i) - 1) * 1000000000)) ” &&
  “ ((0 : Int) <= prev) ” &&
  “ (prev <= 1000000000) ” &&
  “ (SuffixDominantState values (i + 1) total prev) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_5 : solver_entail_wit_2_5 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P012_1139B_chocolates_goal
