import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P060_1930D1_sum_over_all_substrings_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  ((( &( "cover" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (charArray.full s n bits)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  ((( &( "cover" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  ((( &( "cnt" ) )) # Int64 |->_)
  ** ((( &( "cover" ) )) # Int |-> ((i - 1)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (charArray.full s n bits)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (49 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 49) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((cnt + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (cnt + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((k + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 2)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> ((k + 2)))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (cnt + 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (cnt + 1))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + cnt) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + cnt)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + cnt) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + cnt)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> ((k + 2)))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (cnt + 1))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> ((cnt + 1)))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> ((k + 2)))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (cnt + 1))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> ((total + cnt)))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> ((total + cnt)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> ((total + cnt)))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "cnt" ) )) # Int64 |-> (cnt))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n bits)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cover" ) )) # Int |-> (cover))
  ** ((( &( "total" ) )) # Int64 |-> ((total + cnt)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (charArray.full s n bits)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (charArray.full s n bits)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  (charArray.full s n bits)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((0 : Int) * n) * n)) ” &&
  “ (CompletedRows bits (0 : Int) (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  TT && emp 
|--
  “ (CompletedRows bits (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i bits (0 : Int)) = 48) ∨ ((Znth i bits (0 : Int)) = 49)))) (PreH4 : (n = ((@Zlength Int) (bits)))) ,
  (CompletedRows bits (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  (charArray.full s n bits)
|--
  EX base : Int, EX row_total : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= i) ” &&
  “ (i <= n) ” &&
  “ ((i - 1) <= (i - 1)) ” &&
  “ ((i - 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((i - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i i row_total) ” &&
  “ (PrefixCoverSummary bits i i (i - 1) (0 : Int)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  TT && emp 
|--
  EX base : Int, EX row_total : Int,
  “ (i <= i) ” &&
  “ ((i - 1) <= (i - 1)) ” &&
  “ ((i - 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (i - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * ((@Zlength Int) (bits))) * ((@Zlength Int) (bits)))) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((i - i) * ((@Zlength Int) (bits)))) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i i row_total) ” &&
  “ (PrefixCoverSummary bits i i (i - 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1)) ” &&
  “ (k > cover) ” &&
  “ ((Znth k bits (0 : Int)) = 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k > cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Int) (bits)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1) <= cover)) (PreH12 : (cover <= (k + 1))) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= (k - i))) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= ((i * n) * n))) (PreH17 : ((0 : Int) <= row_total)) (PreH18 : (row_total <= ((k - i) * n))) (PreH19 : (total = (base + row_total))) (PreH20 : (CompletedRows bits i base)) (PreH21 : (CurrentRow bits i k row_total)) (PreH22 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ” &&
  “ ((Znth k bits (0 : Int)) ≠ 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Int) (bits)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1) <= cover)) (PreH12 : (cover <= (k + 1))) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= (k - i))) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= ((i * n) * n))) (PreH17 : ((0 : Int) <= row_total)) (PreH18 : (row_total <= ((k - i) * n))) (PreH19 : (total = (base + row_total))) (PreH20 : (CompletedRows bits i base)) (PreH21 : (CurrentRow bits i k row_total)) (PreH22 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (n = ((@Zlength Int) (bits)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < n)) (PreH9 : (i <= k)) (PreH10 : (k <= n)) (PreH11 : ((i - 1) <= cover)) (PreH12 : (cover <= (k + 1))) (PreH13 : ((0 : Int) <= cnt)) (PreH14 : (cnt <= (k - i))) (PreH15 : ((0 : Int) <= base)) (PreH16 : (base <= ((i * n) * n))) (PreH17 : ((0 : Int) <= row_total)) (PreH18 : (row_total <= ((k - i) * n))) (PreH19 : (total = (base + row_total))) (PreH20 : (CompletedRows bits i base)) (PreH21 : (CurrentRow bits i k row_total)) (PreH22 : (PrefixCoverSummary bits i k cover cnt)) ,
  (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)

noncomputable def solver_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ” &&
  “ (k <= cover) ” &&
  “ ((Znth k bits (0 : Int)) = 49) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k <= cover)) (PreH2 : ((Znth k bits (0 : Int)) = 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= (k + 2)) ” &&
  “ ((k + 2) <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + (cnt + 1)) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1)) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1)) ” &&
  “ (CurrentRow bits i (k + 1) (cnt + 1)) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ ((cnt + 1) <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (PrefixCoverSummary bits i (k + 1) (k + 2) (cnt + 1))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CurrentRow bits i (k + 1) (cnt + 1))

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CompletedRows bits i (base + row_total))

noncomputable def solver_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((cnt + 1) <= (((k + 1) - i) * n))

noncomputable def solver_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) (cnt + 1))) (PreH2 : (k > cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((base + row_total) <= ((i * n) * n))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + cnt) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ” &&
  “ (CurrentRow bits i (k + 1) cnt) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ (cnt <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (PrefixCoverSummary bits i (k + 1) cover cnt)

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CurrentRow bits i (k + 1) cnt)

noncomputable def solver_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CompletedRows bits i (base + row_total))

noncomputable def solver_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  (cnt <= (((k + 1) - i) * n))

noncomputable def solver_entail_wit_4_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : ((Znth k bits (0 : Int)) ≠ 49)) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (n = ((@Zlength Int) (bits)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < n)) (PreH10 : (i <= k)) (PreH11 : (k <= n)) (PreH12 : ((i - 1) <= cover)) (PreH13 : (cover <= (k + 1))) (PreH14 : ((0 : Int) <= cnt)) (PreH15 : (cnt <= (k - i))) (PreH16 : ((0 : Int) <= base)) (PreH17 : (base <= ((i * n) * n))) (PreH18 : ((0 : Int) <= row_total)) (PreH19 : (row_total <= ((k - i) * n))) (PreH20 : (total = (base + row_total))) (PreH21 : (CompletedRows bits i base)) (PreH22 : (CurrentRow bits i k row_total)) (PreH23 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((base + row_total) <= ((i * n) * n))

noncomputable def solver_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  EX base_2 : Int, EX row_total_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= ((k + 1) + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= ((k + 1) - i)) ” &&
  “ ((0 : Int) <= base_2) ” &&
  “ (base_2 <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total_2) ” &&
  “ (row_total_2 <= (((k + 1) - i) * n)) ” &&
  “ ((total + cnt) = (base_2 + row_total_2)) ” &&
  “ (CompletedRows bits i base_2) ” &&
  “ (CurrentRow bits i (k + 1) row_total_2) ” &&
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (PrefixCoverSummary bits i (k + 1) cover cnt) ” &&
  “ (CurrentRow bits i (k + 1) cnt) ” &&
  “ (CompletedRows bits i (base + row_total)) ” &&
  “ (cnt <= (((k + 1) - i) * n)) ” &&
  “ ((base + row_total) <= ((i * n) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (PrefixCoverSummary bits i (k + 1) cover cnt)

noncomputable def solver_entail_wit_4_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CurrentRow bits i (k + 1) cnt)

noncomputable def solver_entail_wit_4_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CompletedRows bits i (base + row_total))

noncomputable def solver_entail_wit_4_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  (cnt <= (((k + 1) - i) * n))

noncomputable def solver_entail_wit_4_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (FValue ((@sublist Int) (i) ((k + 1)) (bits)) cnt)) (PreH2 : (k <= cover)) (PreH3 : ((Znth k bits (0 : Int)) = 49)) (PreH4 : (k < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (n = ((@Zlength Int) (bits)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (i <= k)) (PreH12 : (k <= n)) (PreH13 : ((i - 1) <= cover)) (PreH14 : (cover <= (k + 1))) (PreH15 : ((0 : Int) <= cnt)) (PreH16 : (cnt <= (k - i))) (PreH17 : ((0 : Int) <= base)) (PreH18 : (base <= ((i * n) * n))) (PreH19 : ((0 : Int) <= row_total)) (PreH20 : (row_total <= ((k - i) * n))) (PreH21 : (total = (base + row_total))) (PreH22 : (CompletedRows bits i base)) (PreH23 : (CurrentRow bits i k row_total)) (PreH24 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((base + row_total) <= ((i * n) * n))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (((i + 1) * n) * n)) ” &&
  “ (CompletedRows bits (i + 1) total) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  TT && emp 
|--
  “ (CompletedRows bits (i + 1) (base + row_total)) ” &&
  “ ((base + row_total) <= (((i + 1) * n) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  (CompletedRows bits (i + 1) (base + row_total))

noncomputable def solver_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  ((base + row_total) <= (((i + 1) * n) * n))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bits : (List Int)) (s : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  (charArray.full s n bits)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total) ”
  &&  (charArray.full s n bits)
) ∨
(
forall (bits : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= ((i * n) * n))) (PreH10 : (CompletedRows bits i total)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib.Spec  bits total)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bits : (List Int)) (s : Int) (n : Int) (base : Int) (row_total : Int) (i : Int) (k : Int) (cover : Int) (cnt : Int) (total : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (n = ((@Zlength Int) (bits)))) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : (i <= k)) (PreH9 : (k <= n)) (PreH10 : ((i - 1) <= cover)) (PreH11 : (cover <= (k + 1))) (PreH12 : ((0 : Int) <= cnt)) (PreH13 : (cnt <= (k - i))) (PreH14 : ((0 : Int) <= base)) (PreH15 : (base <= ((i * n) * n))) (PreH16 : ((0 : Int) <= row_total)) (PreH17 : (row_total <= ((k - i) * n))) (PreH18 : (total = (base + row_total))) (PreH19 : (CompletedRows bits i base)) (PreH20 : (CurrentRow bits i k row_total)) (PreH21 : (PrefixCoverSummary bits i k cover cnt)) ,
  (charArray.full s n bits)
|--
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ (n = ((@Zlength Int) (bits))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j bits (0 : Int)) = 48) ∨ ((Znth j bits (0 : Int)) = 49))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= k) ” &&
  “ (k <= n) ” &&
  “ ((i - 1) <= cover) ” &&
  “ (cover <= (k + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= (k - i)) ” &&
  “ ((0 : Int) <= base) ” &&
  “ (base <= ((i * n) * n)) ” &&
  “ ((0 : Int) <= row_total) ” &&
  “ (row_total <= ((k - i) * n)) ” &&
  “ (total = (base + row_total)) ” &&
  “ (CompletedRows bits i base) ” &&
  “ (CurrentRow bits i k row_total) ” &&
  “ (PrefixCoverSummary bits i k cover cnt) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char |-> ((Znth k bits (0 : Int))))
  ** (charArray.missing_i s k (0 : Int) n bits)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_goal
