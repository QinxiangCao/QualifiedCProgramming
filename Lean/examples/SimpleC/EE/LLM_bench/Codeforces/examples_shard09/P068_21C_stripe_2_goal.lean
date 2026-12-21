import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P068_21C_stripe_2_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> ((total + (Znth i values (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int64 |-> (total))
|--
  “ ((total + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((total ≠ (-9223372036854775808)) ∨ (3 ≠ (-1))) ” &&
  “ (3 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH5 : (total = (PrefixSum (values) (n)))) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "ways" ) )) # Int64 |->_)
  ** ((( &( "first" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "run" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "third" ) )) # Int64 |-> ((Z.quot total 3)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "first" ) )) # Int64 |->_)
  ** ((( &( "run" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "third" ) )) # Int64 |-> ((Z.quot total 3)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "run" ) )) # Int64 |->_)
  ** ((( &( "third" ) )) # Int64 |-> ((Z.quot total 3)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "third" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((total ≠ (-9223372036854775808)) ∨ (3 ≠ (-1))) ” &&
  “ (3 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "third" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ways" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "first" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "run" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "third" ) )) # Int64 |-> ((Z.quot total 3)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH5 : (total = (PrefixSum (values) (n)))) (PreH6 : (total = (3 * third))) (PreH7 : (((-10000) * n) <= total)) (PreH8 : (total <= (10000 * n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (run = (PrefixSum (values) (i)))) (PreH12 : (first = (FirstCutCount (values) (third) (i)))) (PreH13 : (ways = (ValidPairCount (values) (third) (i)))) (PreH14 : (((-10000) * i) <= run)) (PreH15 : (run <= (10000 * i))) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first <= i)) (PreH18 : ((0 : Int) <= ways)) (PreH19 : (ways <= (100000 * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH5 : (total = (PrefixSum (values) (n)))) (PreH6 : (total = (3 * third))) (PreH7 : (((-10000) * n) <= total)) (PreH8 : (total <= (10000 * n))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= (n - 1))) (PreH11 : (run = (PrefixSum (values) (i)))) (PreH12 : (first = (FirstCutCount (values) (third) (i)))) (PreH13 : (ways = (ValidPairCount (values) (third) (i)))) (PreH14 : (((-10000) * i) <= run)) (PreH15 : (run <= (10000 * i))) (PreH16 : ((0 : Int) <= first)) (PreH17 : (first <= i)) (PreH18 : ((0 : Int) <= ways)) (PreH19 : (ways <= (100000 * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> (run))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((run + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (run + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : (i >= 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : (total = (PrefixSum (values) (n)))) (PreH8 : (total = (3 * third))) (PreH9 : (((-10000) * n) <= total)) (PreH10 : (total <= (10000 * n))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (run = (PrefixSum (values) (i)))) (PreH14 : (first = (FirstCutCount (values) (third) (i)))) (PreH15 : (ways = (ValidPairCount (values) (third) (i)))) (PreH16 : (((-10000) * i) <= run)) (PreH17 : (run <= (10000 * i))) (PreH18 : ((0 : Int) <= first)) (PreH19 : (first <= i)) (PreH20 : ((0 : Int) <= ways)) (PreH21 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((2 * third) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (2 * third)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : (i >= 1)) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : (total = (PrefixSum (values) (n)))) (PreH8 : (total = (3 * third))) (PreH9 : (((-10000) * n) <= total)) (PreH10 : (total <= (10000 * n))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n - 1))) (PreH13 : (run = (PrefixSum (values) (i)))) (PreH14 : (first = (FirstCutCount (values) (third) (i)))) (PreH15 : (ways = (ValidPairCount (values) (third) (i)))) (PreH16 : (((-10000) * i) <= run)) (PreH17 : (run <= (10000 * i))) (PreH18 : ((0 : Int) <= first)) (PreH19 : (first <= i)) (PreH20 : ((0 : Int) <= ways)) (PreH21 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH2 : (i >= 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((ways + first) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ways + first)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ ((first + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (first + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((first + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (first + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((first + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (first + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> ((first + 1)))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> ((ways + first)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** ((( &( "third" ) )) # Int64 |-> (third))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "run" ) )) # Int64 |-> ((run + (Znth i values (0 : Int)))))
  ** ((( &( "first" ) )) # Int64 |-> (first))
  ** ((( &( "ways" ) )) # Int64 |-> (ways))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ (((-10000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((-10000) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 10000)))) (PreH4 : (n = ((@Zlength Int) (values)))) ,
  ((0 : Int) = (PrefixSum (values) ((0 : Int))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((total + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ (((-10000) * (i + 1)) <= (total + (Znth i values (0 : Int)))) ” &&
  “ ((total + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (((-10000) * (i + 1)) <= (total + (Znth i values (0 : Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  ((total + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int)) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int)) ” &&
  “ (total = (PrefixSum (values) (n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) ≠ (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (total = (PrefixSum (values) (n)))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * (Z.quot total 3))) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ ((0 : Int) = (FirstCutCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (ValidPairCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ (((-10000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (10000 * (0 : Int))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (100000 * (0 : Int))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  TT && emp 
|--
  “ ((0 : Int) = (ValidPairCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (FirstCutCount (values) ((Z.quot total 3)) ((0 : Int)))) ” &&
  “ ((0 : Int) = (PrefixSum (values) ((0 : Int)))) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total = (3 * (Z.quot total 3))) ” &&
  “ (total = (PrefixSum (values) (n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((0 : Int) = (ValidPairCount (values) ((Z.quot total 3)) ((0 : Int))))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((0 : Int) = (FirstCutCount (values) ((Z.quot total 3)) ((0 : Int))))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  ((0 : Int) = (PrefixSum (values) ((0 : Int))))

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (((-10000) * n) <= total)

noncomputable def solver_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (total = (3 * (Z.quot total 3)))

noncomputable def solver_entail_wit_4_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : ((Z.rem total 3) = (0 : Int))) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (total = (PrefixSum (values) (i)))) (PreH10 : (((-10000) * i) <= total)) (PreH11 : (total <= (10000 * i))) ,
  (total = (PrefixSum (values) (n)))

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (ways + first)) ” &&
  “ ((ways + first) <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((ways + first) = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((first + 1) = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (third = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (third <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= third) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (third <= (10000 * (i + 1)))

noncomputable def solver_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (((-10000) * (i + 1)) <= third)

noncomputable def solver_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (ways = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  ((first + 1) = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (third = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= (first + 1)) ” &&
  “ ((first + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (third <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= third) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ ((first + 1) = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (third = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (third <= (10000 * (i + 1)))

noncomputable def solver_entail_wit_5_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (((-10000) * (i + 1)) <= third)

noncomputable def solver_entail_wit_5_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (ways = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((first + 1) = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) = third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (third = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_5_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= (ways + first)) ” &&
  “ ((ways + first) <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ((2 * third) <= (10000 * (i + 1))) ” &&
  “ (((-10000) * (i + 1)) <= (2 * third)) ” &&
  “ ((ways + first) = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((2 * third) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((2 * third) <= (10000 * (i + 1)))

noncomputable def solver_entail_wit_5_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (((-10000) * (i + 1)) <= (2 * third))

noncomputable def solver_entail_wit_5_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((ways + first) = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (first = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) = (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((2 * third) = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_5_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (ways = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  (first = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : (i < 1)) (PreH3 : ((i + 1) < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (values)) = n)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH8 : (total = (PrefixSum (values) (n)))) (PreH9 : (total = (3 * third))) (PreH10 : (((-10000) * n) <= total)) (PreH11 : (total <= (10000 * n))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (run = (PrefixSum (values) (i)))) (PreH15 : (first = (FirstCutCount (values) (third) (i)))) (PreH16 : (ways = (ValidPairCount (values) (third) (i)))) (PreH17 : (((-10000) * i) <= run)) (PreH18 : (run <= (10000 * i))) (PreH19 : ((0 : Int) <= first)) (PreH20 : (first <= i)) (PreH21 : ((0 : Int) <= ways)) (PreH22 : (ways <= (100000 * i))) ,
  ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1))))

noncomputable def solver_entail_wit_5_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ ((run + (Znth i values (0 : Int))) <= (10000 * (i + 1))) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= (i + 1)) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int)))) ” &&
  “ (ways = (ValidPairCount (values) (third) ((i + 1)))) ” &&
  “ (first = (FirstCutCount (values) (third) ((i + 1)))) ” &&
  “ ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (((-10000) * (i + 1)) <= (run + (Znth i values (0 : Int))))

noncomputable def solver_entail_wit_5_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (ways = (ValidPairCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  (first = (FirstCutCount (values) (third) ((i + 1))))

noncomputable def solver_entail_wit_5_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((run + (Znth i values (0 : Int))) ≠ third)) (PreH2 : ((run + (Znth i values (0 : Int))) ≠ (2 * third))) (PreH3 : (i >= 1)) (PreH4 : ((i + 1) < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (values)) = n)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH9 : (total = (PrefixSum (values) (n)))) (PreH10 : (total = (3 * third))) (PreH11 : (((-10000) * n) <= total)) (PreH12 : (total <= (10000 * n))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (run = (PrefixSum (values) (i)))) (PreH16 : (first = (FirstCutCount (values) (third) (i)))) (PreH17 : (ways = (ValidPairCount (values) (third) (i)))) (PreH18 : (((-10000) * i) <= run)) (PreH19 : (run <= (10000 * i))) (PreH20 : ((0 : Int) <= first)) (PreH21 : (first <= i)) (PreH22 : ((0 : Int) <= ways)) (PreH23 : (ways <= (100000 * i))) ,
  ((run + (Znth i values (0 : Int))) = (PrefixSum (values) ((i + 1))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values ways) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values ways) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values ways)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH5 : (total = (PrefixSum (values) (n)))) (PreH6 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int))) ,
  (int64Array.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib.Spec  values (0 : Int)) ”
  &&  (int64Array.full a n values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (total = (PrefixSum (values) (i)))) (PreH9 : (((-10000) * i) <= total)) (PreH10 : (total <= (10000 * i))) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (total = (PrefixSum (values) (i))) ” &&
  “ (((-10000) * i) <= total) ” &&
  “ (total <= (10000 * i)) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (total : Int) (third : Int) (i : Int) (run : Int) (first : Int) (ways : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000)))) (PreH6 : (total = (PrefixSum (values) (n)))) (PreH7 : (total = (3 * third))) (PreH8 : (((-10000) * n) <= total)) (PreH9 : (total <= (10000 * n))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= (n - 1))) (PreH12 : (run = (PrefixSum (values) (i)))) (PreH13 : (first = (FirstCutCount (values) (third) (i)))) (PreH14 : (ways = (ValidPairCount (values) (third) (i)))) (PreH15 : (((-10000) * i) <= run)) (PreH16 : (run <= (10000 * i))) (PreH17 : ((0 : Int) <= first)) (PreH18 : (first <= i)) (PreH19 : ((0 : Int) <= ways)) (PreH20 : (ways <= (100000 * i))) ,
  (int64Array.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((-10000) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 10000))) ” &&
  “ (total = (PrefixSum (values) (n))) ” &&
  “ (total = (3 * third)) ” &&
  “ (((-10000) * n) <= total) ” &&
  “ (total <= (10000 * n)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (run = (PrefixSum (values) (i))) ” &&
  “ (first = (FirstCutCount (values) (third) (i))) ” &&
  “ (ways = (ValidPairCount (values) (third) (i))) ” &&
  “ (((-10000) * i) <= run) ” &&
  “ (run <= (10000 * i)) ” &&
  “ ((0 : Int) <= first) ” &&
  “ (first <= i) ” &&
  “ ((0 : Int) <= ways) ” &&
  “ (ways <= (100000 * i)) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)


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
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_5 : solver_entail_wit_5_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_6 : solver_entail_wit_5_6 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_goal
